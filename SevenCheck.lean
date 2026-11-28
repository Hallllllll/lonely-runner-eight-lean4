import SevenReduction

namespace LonelyRunner.Seven

def window : ℕ := 2^125 - 1

/-- Nat masks share a single set of bit positions, the numerators at denominator 248. -/
def overlap (row : ℕ → ℕ) : List ℕ → ℕ
  | [] => window
  | x :: xs => row x &&& overlap row xs

private theorem overlap_spec (row : ℕ → ℕ) (xs : List ℕ) (a : ℕ) :
    (overlap row xs).testBit a = true ↔ a < 125 ∧ ∀ x ∈ xs, (row x).testBit a = true := by
  induction xs with
  | nil => rw [overlap,window,Nat.testBit_two_pow_sub_one]; simp
  | cons x xs ih => simp [overlap,Nat.testBit_and,ih]; tauto

abbrev Points := List (Fin 248)
def Solves (ys : Points) := ∃ a : Fin 125, ∀ y ∈ ys, Good 31 a.val y.val
def Shape (ys : Points) :=
  2 ≤ (ys.filter (fun y => y.val % 2 == 1)).length ∧ ∃ y ∈ ys, 8 ∣ y.val

def RowOK (row : ℕ → ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ y : Fin 248, ∀ a : Fin 125, (row d (y.val % d)).testBit a.val = true → Good 31 a.val y.val

private theorem hit {ys : Points} {d : ℕ} {row : ℕ → ℕ → ℕ} (ok : RowOK row d)
    (h : overlap (row d) (ys.map (fun y => y.val % d)) ≠ 0) : Solves ys := by
  obtain ⟨a,ha⟩ := Nat.exists_testBit_of_ne_zero h
  obtain ⟨lt, bits⟩ := (overlap_spec ..).mp ha
  exact ⟨⟨a,lt⟩, fun y hy => ok y ⟨a,lt⟩ (bits _ (List.mem_map_of_mem hy))⟩

/-- Check both lifts of each entry. Order and multiplicities are retained. -/
def doubles (d : ℕ) : List ℕ → (List ℕ → Bool) → Bool
  | [], f => f []
  | x :: xs, f => doubles d xs (fun zs => f (x::zs) && f ((x+d)::zs))

private theorem doubles_sound (d : ℕ) (hd : 0 < d) (ys : Points) (f : List ℕ → Bool)
    (h : doubles d (ys.map (fun y => y.val % d)) f = true) :
    f (ys.map (fun y => y.val % (2*d))) = true := by
  induction ys generalizing f with
  | nil => exact h
  | cons y ys ih =>
    have both := ih (fun zs => f (y.val % d :: zs) && f ((y.val % d+d)::zs)) h
    simp only [Bool.and_eq_true] at both
    have hm : (y.val % (2*d)) % d = y.val % d := Nat.mod_mod_of_dvd _ (dvd_mul_left d 2)
    have lt := Nat.mod_lt y.val (by omega : 0 < 2*d)
    have e : y.val % (2*d) = y.val % d ∨ y.val % (2*d) = y.val % d + d := by
      by_cases low : y.val % (2*d) < d
      · exact Or.inl (by rwa [Nat.mod_eq_of_lt low] at hm)
      · have he := Nat.mod_eq_sub_mod (show d ≤ y.val % (2*d) by omega)
        rw [he, Nat.mod_eq_of_lt (by omega)] at hm
        omega
    rcases e with e | e <;> simp only [List.map_cons,e] <;> first | exact both.1 | exact both.2

def possible (g : ℕ) (xs : List ℕ) : Bool :=
  decide (2 ≤ (xs.filter (fun x => x%2 == 1)).length) && xs.any (fun x => x%g == 0)

private theorem possible_sound (ys : Points) (shape : Shape ys) (d g : ℕ)
    (he : 2 ∣ d) (hg : g ∣ d) (h8 : g ∣ 8) :
    possible g (ys.map (fun y => y.val % d)) = true := by
  obtain ⟨ho,y,hy,hd⟩ := shape
  unfold possible
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.filter_map,
    List.length_map,Function.comp_def,Nat.mod_mod_of_dvd _ he]
  refine ⟨ho,_,List.mem_map_of_mem hy,?_⟩
  simp only [beq_iff_eq,Nat.mod_mod_of_dvd _ hg]
  exact Nat.mod_eq_zero_of_dvd (h8.trans hd)

def lastGrid (row : ℕ → ℕ → ℕ) (xs : List ℕ) : Bool :=
  !possible 8 xs || overlap (row 248) xs != 0

def midGrid (row : ℕ → ℕ → ℕ) (xs : List ℕ) : Bool :=
  !possible 4 xs || overlap (row 124) xs != 0 || doubles 124 xs (lastGrid row)

def firstLift (row : ℕ → ℕ → ℕ) (xs : List ℕ) : Bool :=
  !possible 2 xs || overlap (row 62) xs != 0 || doubles 62 xs (midGrid row)

def gridCheck (row : ℕ → ℕ → ℕ) (xs : List ℕ) : Bool :=
  overlap (row 31) xs != 0 || doubles 31 xs (firstLift row)

theorem gridCheck_sound (row : ℕ → ℕ → ℕ)
    (h₁ : RowOK row 31) (h₂ : RowOK row 62) (h₃ : RowOK row 124) (h₄ : RowOK row 248)
    (ys : Points) (shape : Shape ys) (h : gridCheck row (ys.map (fun y => y.val % 31)) = true) :
    Solves ys := by
  simp only [gridCheck,Bool.or_eq_true,bne_iff_ne] at h
  rcases h with h|h
  · exact hit h₁ h
  have h := doubles_sound 31 (by decide) ys _ h
  simp only [firstLift,possible_sound ys shape 62 2 (by decide) (by decide) (by decide),
    Bool.not_true,Bool.false_or,Bool.or_eq_true,bne_iff_ne] at h
  rcases h with h|h
  · exact hit h₂ h
  have h := doubles_sound 62 (by decide) ys _ h
  simp only [midGrid,possible_sound ys shape 124 4 (by decide) (by decide) (by decide),
    Bool.not_true,Bool.false_or,Bool.or_eq_true,bne_iff_ne] at h
  rcases h with h|h
  · exact hit h₃ h
  have h := doubles_sound 124 (by decide) ys _ h
  simp only [lastGrid,possible_sound ys shape 248 8 (by decide) (by decide) (by decide),
    Bool.not_true,Bool.false_or,bne_iff_ne] at h
  exact hit h₄ h

def sortedCheck : ℕ → ℕ → (List ℕ → Bool) → Bool
  | 0, _, f => f []
  | n+1, lo, f => (List.range' lo (16-lo)).all fun x =>
      sortedCheck n x (fun xs => f (x::xs))

theorem sortedCheck_sound {xs : List ℕ} {lo n : ℕ} {f : List ℕ → Bool}
    (len : xs.length = n) (sort : xs.Pairwise (· ≤ ·)) (bounds : ∀ x ∈ xs, lo ≤ x ∧ x < 16)
    (check : sortedCheck n lo f = true) : f xs = true := by
  induction xs generalizing n lo f with
  | nil => subst n; exact check
  | cons x xs ih =>
    simp only [List.length_cons] at len
    subst n
    obtain ⟨front,sort⟩ := List.pairwise_cons.mp sort
    have hx := bounds x (by simp)
    apply ih (f := fun ys => f (x::ys)) rfl sort (fun y hy =>
      ⟨front y hy,(bounds y (by simp [hy])).2⟩)
    apply List.all_eq_true.mp check
    rw [List.mem_range']; exact ⟨x-lo,by omega,by omega⟩

end LonelyRunner.Seven
