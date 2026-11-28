module

public import LonelyRunner.GcdLift
public import Mathlib.Data.Nat.ModEq

@[expose] public noncomputable section
namespace LonelyRunner.GridSplit

private def badShifts (q n v : ℕ) (t : ℝ) : Finset (Fin q) :=
  Finset.univ.filter fun a => Gap ((t + (a.val : ℝ) / q) * v) < 1/(n:ℝ)

/-- A bad shift gives an integer in an open interval of length 2q/n.
Coprimality makes the integer labels distinct across different shifts. -/
private theorem interval_bound {q n v b : ℕ} (hq : 0 < q) (hn : 0 < n)
    (cop : q.Coprime v) (t : ℝ) (lo : ℤ)
    (fits : ∀ z : ℤ, |(q:ℝ)*t*v + z| < (q:ℝ)/n → lo ≤ z ∧ z < lo+b) :
    (badShifts q n v t).card ≤ b := by
  classical
  let S := badShifts q n v t
  have labels (a : S) : ∃ m : ℤ,
      |(q:ℝ)*t*v + ((a.val.val:ℤ)*v - (q:ℤ)*m : ℤ)| < (q:ℝ)/n := by
    have h := (Finset.mem_filter.mp a.property).2
    have missing : ¬ ∀ m : ℤ, 1/(n:ℝ) ≤ |(t + (a.val.val:ℝ)/q)*v-m| :=
      fun all => h.not_ge ((gap_ge_iff _ _).mpr all)
    push Not at missing
    obtain ⟨m,hm⟩ := missing
    refine ⟨m,?_⟩
    have Q : (0:ℝ)<q := by exact_mod_cast hq
    have eq : (q:ℝ)*t*v + ((a.val.val:ℤ)*v-(q:ℤ)*m : ℤ) =
        q*((t+(a.val.val:ℝ)/q)*v-m) := by push_cast; field_simp; ring
    rw [eq,abs_mul,abs_of_pos Q]
    convert mul_lt_mul_of_pos_left hm Q using 1 <;> ring
  choose m hm using labels
  let z (a : S) : ℤ := (a.val.val:ℤ)*v-(q:ℤ)*m a
  have bounds a : lo ≤ z a ∧ z a < lo+b := fits _ (hm a)
  let code (a : S) : Fin b := ⟨(z a-lo).toNat, by have := bounds a; omega⟩
  have inj : Function.Injective code := by
    intro a d he
    have eq := congrArg Fin.val he
    change (z a-lo).toNat = (z d-lo).toNat at eq
    have za : z a = z d := by have := bounds a; have := bounds d; omega
    dsimp [z] at za
    have cong : a.val.val*v ≡ d.val.val*v [MOD q] := Nat.modEq_iff_dvd.mpr
      ⟨m d - m a, by push_cast; linear_combination -za⟩
    have same := Nat.ModEq.cancel_right_of_coprime cop cong
    apply Subtype.ext
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt a.val.isLt, Nat.mod_eq_of_lt d.val.isLt] using same
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective code inj

private theorem missed {q : ℕ} (s : Finset (Fin q)) (lt : s.card < q) : ∃ j, j ∉ s := by
  by_contra! all
  rw [Finset.eq_univ_of_forall all,Finset.card_univ,Fintype.card_fin] at lt
  exact lt_irrefl _ lt

/-- For each unit speed at most b shifts can fail when nb ≥ 2q. -/
theorem repair {ι : Type*} [Fintype ι] {q n b : ℕ} (v : ι → ℕ) (t : ℝ)
    (hq : 0<q) (hn : 0<n) (width : 2*q ≤ n*b)
    (units : ∀ i, ¬q ∣ v i → q.Coprime (v i))
    (budget : (Finset.univ.filter fun i => ¬q ∣ v i).card*b < q)
    (safe : ∀ i, q ∣ v i → 1/(n:ℝ) ≤ Gap (t*v i)) :
    ∃ j : Fin q, ∀ i, 1/(n:ℝ) ≤ Gap ((t+(j.val:ℝ)/q)*v i) := by
  classical
  let E := Finset.univ.filter fun i => ¬q ∣ v i
  let U := E.biUnion fun i => badShifts q n (v i) t
  have each i (hi : i∈E) : (badShifts q n (v i) t).card ≤ b := by
    let x : ℝ := -(q:ℝ)*t*v i-q/n
    apply interval_bound hq hn (units i (Finset.mem_filter.mp hi).2) t (⌊x⌋+1)
    intro z hz
    have span : 2*(q:ℝ)/n ≤ b := (div_le_iff₀ (by exact_mod_cast hn)).mpr (by exact_mod_cast (by simpa [mul_comm] using width : 2*q ≤ b*n))
    have ends := abs_lt.mp hz
    have left : x < (z:ℝ) := by dsimp [x]; linarith
    have right : (z:ℝ) < x+b := by dsimp [x]; linarith [show (2:ℝ)*q/n = q/n + q/n by ring, ends.2]
    constructor
    · exact Int.add_one_le_iff.mpr (Int.floor_lt.mpr left)
    · have top := Int.lt_floor_add_one x
      exact_mod_cast (by push_cast; linarith : (z:ℝ) < ((⌊x⌋+1+(b:ℤ):ℤ):ℝ))
  obtain ⟨j,hj⟩ := missed U (lt_of_le_of_lt (Finset.card_biUnion_le_card_mul E _ b each) budget)
  refine ⟨j,fun i => ?_⟩
  by_cases div : q ∣ v i
  · obtain ⟨w,hw⟩ := div
    have Q : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
    have eq : (t+(j.val:ℝ)/q)*v i = t*v i + (j.val*w:ℕ) := by
      rw [hw]; push_cast; field_simp
    rw [eq]
    apply (gap_ge_iff _ _).mpr
    intro z
    have h := (gap_ge_iff _ _).mp (safe i ⟨w,hw⟩) (z-(j.val*w:ℕ))
    push_cast at *
    convert h using 2 <;> ring
  · by_contra! bad
    exact hj (Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,div⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩)

/-- A finite-grid proof of the classical half-density bound. The denominator
nP−1 is coprime to every selected speed. Keeping the endpoints improves the
union count by one residue for each speed. -/
private theorem half_density {ι : Type*} [Fintype ι] (v : ι → ℕ) (S : Finset ι)
    (positive : ∀ i ∈ S, 0 < v i) {n : ℕ} (hn : 2 < n) (size : 2*S.card ≤ n) :
    ∃ t : ℝ, ∀ i ∈ S, 1/(n:ℝ) ≤ Gap (t*v i) := by
  classical
  let P := ∏ i ∈ S, v i
  have pos : 0<P := Finset.prod_pos positive
  let d := n*P-1
  have hl : 2 < n*P := lt_of_lt_of_le hn (Nat.le_mul_of_pos_right n pos)
  have hd : 0<d := by dsimp [d]; omega
  have succ : d+1=n*P := by dsimp [d]; omega
  have ltP : (d:ℝ)/n < P := (div_lt_iff₀ (by exact_mod_cast (show 0<n by omega))).mpr (by
    exact_mod_cast (show d<P*n by rw [mul_comm]; omega))
  have cop i (hi : i ∈ S) : d.Coprime (v i) :=
    (Nat.coprime_self_sub_left (by omega : 1≤n*P)).mpr (Nat.coprime_one_left _)
      |>.of_dvd_right ((Finset.dvd_prod_of_mem v hi).trans (dvd_mul_left P n))
  let b := 2*P-1
  have bound i (hi : i∈S) : (badShifts d n (v i) 0).card ≤ b := by
    apply interval_bound hd (by omega) (cop i hi) 0 (1-(P:ℤ))
    intro z ht
    simp only [mul_zero,zero_mul,zero_add] at ht
    obtain ⟨lo,up⟩ := abs_lt.mp (ht.trans ltP)
    have l : -(P:ℤ)<z := by exact_mod_cast lo
    have r : z<(P:ℤ) := by exact_mod_cast up
    dsimp [b]
    omega
  have room : S.card*b < d := by
    have count := Nat.mul_le_mul_right P size
    have width : b+1=2*P := by dsimp [b]; omega
    by_cases h : S.card ≤ 1
    · have hb := Nat.mul_le_mul_right b h
      have more := Nat.mul_le_mul_right P (show 3 ≤ n by omega)
      omega
    · have eq : S.card*b + S.card = 2*S.card*P := by
        calc
          _ = S.card*(b+1) := by ring
          _ = _ := by rw [width]; ring
      omega
  obtain ⟨j,hj⟩ := missed (S.biUnion fun i => badShifts d n (v i) 0)
    ((Finset.card_biUnion_le_card_mul S _ b bound).trans_lt room)
  refine ⟨(j.val:ℝ)/d,fun i hi => ?_⟩
  by_contra! bad
  exact hj (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using bad⟩⟩)

/-- Two successive rational grids suffice when the divisible part has at most
half the target denominator in size and the remaining unit speeds fit the
finite shift budget. There is no preceding-case assumption. -/
theorem split_witness {ι : Type*} [Fintype ι] (v : ι → ℕ) (positive : ∀ i, 0<v i)
    {q n b : ℕ} (hq : 0<q) (hn : 2<n) (width : 2*q≤n*b)
    (units : ∀ i, ¬q ∣ v i → q.Coprime (v i))
    (part : 2*(Finset.univ.filter fun i => q ∣ v i).card ≤ n)
    (budget : (Finset.univ.filter fun i => ¬q ∣ v i).card*b < q) :
    ∃ T : ℝ, ∀ i, 1/(n:ℝ) ≤ Gap (T*v i) := by
  obtain ⟨t,ht⟩ := half_density v _ (fun i _ => positive i) hn part
  obtain ⟨j,hj⟩ := repair v t hq (by omega) width units budget
    (fun i hi => ht i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
  exact ⟨_,hj⟩

/-- In thirteen coordinates, exactly seven multiples of a prime greater than
36 suffice for a real witness at the full fourteen-runner gap. -/
theorem fourteen_of_seven_multiples (v : Fin 13 → ℕ) (positive : ∀ i, 0<v i)
    {q : ℕ} (prime : q.Prime) (large : 36<q)
    (seven : (Finset.univ.filter fun i => q ∣ v i).card=7) :
    ∃ t : ℝ, ∀ i, 1/(14:ℝ) ≤ Gap (t*v i) := by
  have cards := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i : Fin 13 => q ∣ v i)
  simp only [seven,Finset.card_univ,Fintype.card_fin] at cards
  apply split_witness (n:=14) (b:=(q+6)/7) v positive prime.pos (by decide) (by omega)
    (fun i hi => prime.coprime_iff_not_dvd.mpr hi) (by omega)
  have six : (Finset.univ.filter fun i => ¬q ∣ v i).card=6 := by omega
  rw [six]
  omega

/-- The same construction at the preceding twelve-speed base requires only
the stated divisibility pattern and positivity of all speeds. -/
theorem twelve_of_six_multiples (v : Fin 12 → ℕ) (positive : ∀ i, 0<v i)
    {q : ℕ} (prime : q.Prime) (large : 72<q)
    (six : (Finset.univ.filter fun i => q ∣ v i).card=6) :
    ∃ t : ℝ, ∀ i, 1/(13:ℝ) ≤ Gap (t*v i) := by
  have cards := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i : Fin 12 => q ∣ v i)
  simp only [six,Finset.card_univ,Fintype.card_fin] at cards
  apply split_witness (n:=13) (b:=(2*q+12)/13) v positive prime.pos (by decide) (by omega)
    (fun i hi => prime.coprime_iff_not_dvd.mpr hi) (by omega)
  have rest : (Finset.univ.filter fun i => ¬q ∣ v i).card=6 := by omega
  rw [rest]
  omega

#print axioms twelve_of_six_multiples
#print axioms repair
#print axioms split_witness
#print axioms fourteen_of_seven_multiples
end LonelyRunner.GridSplit
