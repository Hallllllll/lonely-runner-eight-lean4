-- SPDX-License-Identifier: Apache-2.0
import Seven31

namespace LonelyRunner.Seven.CoverTree

abbrev Point (p : ℕ) := Fin (8*p)
abbrev Row := ℕ → ℕ → ℕ

def projection {p : ℕ} (d : ℕ) (ys : List (Point p)) := ys.map (fun y => y.val % d)

def Solves (p : ℕ) (ys : List (Point p)) : Prop :=
  ∃ a : Fin (4*p+1), Good p a.val 8 ∧ ∀ y ∈ ys, Good p a.val y.val

def Bad (p : ℕ) (ys : List (Point p)) : Prop :=
  2 ≤ (ys.filter (fun y => y.val % 2 == 1)).length ∧ ¬Solves p ys

private theorem perm_bad {ys zs : List (Point p)} (perm : ys.Perm zs) (h : Bad p ys) : Bad p zs := by
  refine ⟨(perm.filter _).length_eq ▸ h.1, ?_⟩
  rintro ⟨a,ha,hs⟩
  exact h.2 ⟨a,ha,fun x hx => hs x (perm.mem_iff.mp hx)⟩

def RowOK (p : ℕ) (row : Row) (d : ℕ) : Prop :=
  ∀ y : Point p, ∀ a : Fin (4*p+1), (row d (y.val % d)).testBit a.val = true → Good p a.val y.val

/-- Every set bit supplies a numerator for the anchor and the chosen coordinates. -/
def Protect (p u : ℕ) (ys : List (Point p)) : Prop :=
  ∀ a, u.testBit a = true → a < 4*p+1 ∧ Good p a 8 ∧ ∀ y ∈ ys, Good p a y.val

def anchor (p : ℕ) (row : Row) := (2^(4*p+1)-1) &&& row (8*p) 8

private theorem anchor_ok (hp : 8 < 8*p) (ok : RowOK p row (8*p)) :
    Protect p (anchor p row) [] := by
  intro a ha
  simp only [anchor,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at ha
  exact ⟨ha.1,ok ⟨8,hp⟩ ⟨a,ha.1⟩ (by simpa [Nat.mod_eq_of_lt hp] using ha.2), by simp⟩

private theorem extend {ys : List (Point p)} (hu : Protect p u ys) (ok : RowOK p row d)
    (x : Point p) : Protect p (u &&& row d (x.val%d)) (x::ys) := by
  intro a ha
  simp only [Nat.testBit_and,Bool.and_eq_true] at ha
  obtain ⟨lt,ha₈,hs⟩ := hu a ha.1
  refine ⟨lt,ha₈,?_⟩
  exact List.forall_mem_cons.mpr ⟨ok x ⟨a,lt⟩ ha.2,hs⟩

def common (r : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], u => u
  | x::xs, u => common r xs (u &&& r x)

private theorem common_bits (r : ℕ → ℕ) (xs : List ℕ) (a u : ℕ) :
    (common r xs u).testBit a = true ↔ u.testBit a = true ∧ ∀ x ∈ xs, (r x).testBit a = true := by
  induction xs generalizing u with
  | nil => simp [common]
  | cons x xs ih => simp [common,ih,Nat.testBit_and]; tauto

private theorem close {acc rest : List (Point p)} (hu : Protect p u acc)
    (ok : RowOK p row d) (bad : Bad p (acc++rest))
    (hit : common (row d) (projection d rest) u ≠ 0) : False := by
  obtain ⟨a,ha⟩ := Nat.exists_testBit_of_ne_zero hit
  obtain ⟨bit,members⟩ := (common_bits ..).mp ha
  obtain ⟨lt,h₈,hs⟩ := hu a bit
  apply bad.2
  refine ⟨⟨a,lt⟩,h₈,fun y hy => ?_⟩
  rcases List.mem_append.mp hy with hy|hy
  · exact hs y hy
  · exact ok y ⟨a,lt⟩ (members _ (List.mem_map_of_mem hy))

private theorem lift_cases (d n : ℕ) (hd : 0 < d) :
    n%(2*d) = n%d ∨ n%(2*d) = n%d+d := by
  have hm := Nat.mod_mod_of_dvd n (dvd_mul_left d 2)
  have lt := Nat.mod_lt n (by omega : 0 < 2*d)
  by_cases low : n%(2*d) < d
  · exact Or.inl (by rwa [Nat.mod_eq_of_lt low] at hm)
  · rw [Nat.mod_eq_sub_mod (show d ≤ n%(2*d) by omega),Nat.mod_eq_of_lt (by omega)] at hm
    omega

/-- Refine one coordinate at a time. A universal numerator closes the whole box. -/
def split (d : ℕ) (row : Row) (next : List ℕ → Bool) : List ℕ → List ℕ → ℕ → Bool
  | [], acc, u => u != 0 || next acc
  | x::xs, acc, u => common (row d) (x::xs) u != 0 ||
      (split d row next xs (x::acc) (u &&& row (2*d) x) &&
       split d row next xs ((x+d)::acc) (u &&& row (2*d) (x+d)))

private theorem split_sound (hd : 0 < d) (lo : RowOK p row d) (hi : RowOK p row (2*d))
    (next : List ℕ → Bool) (cont : ∀ zs : List (Point p), Bad p zs →
      next (projection (2*d) zs) = true → False)
    (rest acc : List (Point p)) (hu : Protect p u acc) (bad : Bad p (acc++rest))
    (h : split d row next (projection d rest) (projection (2*d) acc) u = true) : False := by
  induction rest generalizing acc u with
  | nil =>
    simp only [projection,List.map_nil,split,Bool.or_eq_true,bne_iff_ne] at h
    rcases h with hit|h
    · exact close hu lo bad (rest:=[]) hit
    · exact cont acc (by simpa using bad) h
  | cons x xs ih =>
    change (_ || (_ && _)) = true at h
    simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne] at h
    rcases h with hit|both
    · exact close hu lo bad hit
    have bad' : Bad p ((x::acc)++xs) := perm_bad List.perm_middle bad
    apply ih (acc:=x::acc) (extend hu hi x) bad'
    rcases lift_cases d x.val hd with hx|hx <;> simp only [projection,List.map_cons,hx]
    · exact both.1
    · exact both.2

/-- Three binary refinements from p to 8p. The parity filter applies once parity is visible. -/
def layers (p : ℕ) (row : Row) : ℕ → ℕ → List ℕ → Bool
  | 0,d,xs => (decide (2 ∣ d) && (xs.filter (fun x => x%2 == 1)).length < 2) ||
      common (row d) xs (anchor p row) != 0
  | n+1,d,xs => (decide (2 ∣ d) && (xs.filter (fun x => x%2 == 1)).length < 2) ||
      split d row (layers p row n (2*d)) xs [] (anchor p row)

private theorem no_parity_cut {ys : List (Point p)} (h : Bad p ys) (d : ℕ) :
    (decide (2 ∣ d) && ((projection d ys).filter (fun x => x%2 == 1)).length < 2) = false := by
  by_cases he : 2 ∣ d
  · have le := h.1
    simp [projection,List.filter_map,Function.comp_def,Nat.mod_mod_of_dvd _ he,he,not_lt.mpr le]
  · simp [he]

theorem layers_sound (hp : 8 < 8*p) (last : RowOK p row (8*p)) (n d : ℕ) (hd : 0 < d)
    (ok : ∀ i ≤ n, RowOK p row (2^i*d)) (ys : List (Point p)) (bad : Bad p ys)
    (h : layers p row n d (projection d ys) = true) : False := by
  have hu := anchor_ok hp last
  have low : RowOK p row d := by simpa using ok 0 (Nat.zero_le _)
  induction n generalizing d ys with
  | zero =>
    simp only [layers,no_parity_cut bad,Bool.false_or,bne_iff_ne] at h
    exact close (acc:=[]) hu low bad h
  | succ n ih =>
    simp only [layers,no_parity_cut bad,Bool.false_or] at h
    have ok' (i) (hi : i ≤ n) : RowOK p row (2^i*(2*d)) := by
      simpa only [pow_succ,Nat.mul_assoc] using ok (i+1) (by omega)
    have high : RowOK p row (2*d) := by simpa using ok' 0 (by omega)
    exact split_sound hd low high _ (fun zs hb hh => ih _ (by omega) ok' zs hb hh high)
      ys [] hu bad h

/-- Earlier siblings have ruled out their chosen row throughout the remaining tuple. -/
def fan (f : ℕ → List ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], _ => true
  | x::xs, pool => f x pool && fan f xs (pool.erase x)

private theorem fan_select {rest : List (Point p)} (key : Point p → ℕ) (opts pool : List ℕ)
    (f : ℕ → List ℕ → Bool) (domain : ∀ y ∈ rest, key y ∈ pool)
    (hit : ∃ y ∈ rest, key y ∈ opts) (h : fan f opts pool = true) :
    ∃ y ∈ rest, ∃ next, (∀ z ∈ rest, key z ∈ next) ∧ f (key y) next = true := by
  induction opts generalizing pool with
  | nil => simp at hit
  | cons x opts ih =>
    simp only [fan,Bool.and_eq_true] at h
    by_cases found : ∃ y ∈ rest, key y = x
    · obtain ⟨y,hy,eq⟩ := found
      exact ⟨y,hy,pool,domain,eq ▸ h.1⟩
    · have domain' (y) (hy : y ∈ rest) : key y ∈ pool.erase x := by
        rw [List.mem_erase_of_ne (fun e => found ⟨y,hy,e⟩)]
        exact domain y hy
      obtain ⟨y,hy,mem⟩ := hit
      exact ih _ domain' ⟨y,hy,(List.mem_cons.mp mem).resolve_left (fun e => found ⟨y,hy,e⟩)⟩ h.2

def options (r : ℕ → ℕ) (u : ℕ) (pool : List ℕ) :=
  if u.testBit u.log2 then pool.filter (fun x => !(r x).testBit u.log2) else pool

/-- Branch only on a speed that can invalidate the pivot time. A zero mask admits every row. -/
def cover (p : ℕ) (row : Row) (leaf : List ℕ → Bool) :
    ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0,_,acc,u => u != 0 || leaf acc
  | n+1,pool,acc,u => fan (fun x next =>
      cover p row leaf n next (x::acc) (u &&& row p x)) (options (row p) u pool) pool

theorem cover_sound (low : RowOK p row p) (leaf : List ℕ → Bool)
    (cont : ∀ ys : List (Point p), Bad p ys → leaf (projection p ys) = true → False)
    (rest acc : List (Point p)) (domain : ∀ y ∈ rest, y.val%p ∈ pool)
    (hu : Protect p u acc) (bad : Bad p (acc++rest))
    (h : cover p row leaf rest.length pool (projection p acc) u = true) : False := by
  induction hlen : rest.length generalizing rest acc u pool with
  | zero =>
    obtain rfl : rest = [] := List.length_eq_zero_iff.mp hlen
    simp only [List.length_nil,cover,Bool.or_eq_true,bne_iff_ne] at h
    rcases h with hit|h
    · exact close (rest:=[]) hu low bad hit
    · exact cont acc (by simpa using bad) h
  | succ n ih =>
    have hit : ∃ y ∈ rest, y.val % p ∈ options (row p) u pool := by
      by_contra! none
      unfold options at none
      split at none
      next bit =>
        obtain ⟨lt,h₈,prior⟩ := hu _ bit
        apply bad.2
        refine ⟨⟨_,lt⟩,h₈,fun y hy => ?_⟩
        rcases List.mem_append.mp hy with hy|hy
        · exact prior y hy
        · apply low y ⟨_,lt⟩
          have := none y hy
          simpa [domain y hy] using this
      next =>
        cases rest with
        | nil => simp_all
        | cons y ys => exact none y (by simp) (domain y (by simp))
    rw [hlen] at h
    obtain ⟨y,hy,next,hn,child⟩ := fan_select _ _ _ _ domain hit h
    obtain ⟨as,bs,rfl⟩ := List.append_of_mem hy
    have perm : ((acc++as)++y::bs).Perm ((y::acc)++(as++bs)) := by
      simpa [List.append_assoc] using (List.perm_middle (a:=y) (l₁:=acc++as) (l₂:=bs))
    have len : (as++bs).length = n := by simp at hlen ⊢; omega
    apply ih (as++bs) (y::acc) (fun z hz => hn z (by simpa using
      (show z ∈ as ∨ z = y ∨ z ∈ bs by simpa using (List.mem_append.mp hz).imp_right Or.inr)))
      (extend hu low y) (perm_bad perm (by simpa [List.append_assoc] using bad))
      (by simpa only [len,projection,List.map_cons] using child)
    exact len

/-- A checked tree supplies a numerator for six speeds and the normalized speed 8. -/
theorem solve_of_checked (hp : 8 < 8*p) (row : Row)
    (ok : ∀ i ≤ 3, RowOK p row (2^i*p)) (pool : List ℕ) (early : ℕ)
    (checked : cover p row (layers p row 3 p) 6 pool [] (anchor p row &&& early) = true)
    (ys : List (Point p)) (len : ys.length = 6) (domain : ∀ y ∈ ys, y.val%p ∈ pool)
    (odds : 2 ≤ (ys.filter (fun y => y.val%2 == 1)).length) : Solves p ys := by
  by_contra no
  have low : RowOK p row p := by simpa using ok 0 (by decide)
  have last : RowOK p row (8*p) := by simpa using ok 3 (by decide)
  have hu := anchor_ok hp last
  have safe : Protect p (anchor p row &&& early) [] := by
    intro a h
    simp only [Nat.testBit_and,Bool.and_eq_true] at h
    exact hu a h.1
  apply cover_sound low _ (layers_sound hp last 3 p (by omega) ok) ys [] domain
    safe ⟨odds,no⟩
  simpa only [len,projection,List.map_nil] using checked

end LonelyRunner.Seven.CoverTree
