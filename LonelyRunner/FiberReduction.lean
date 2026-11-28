module

public import LonelyRunner.GcdLift
public import LonelyRunner.GateSum

@[expose] public noncomputable section
namespace LonelyRunner

/-- Each nonzero base residue tuple has a positive level closing its entire fiber.
A row closes by a common rational witness or a preserved divisor ≤ 7 of twelve speeds. -/
def ClosesFiber14 (p : ℕ) : Prop :=
  ∀ r : Fin 13 → Fin p, (∀ i, (r i).val ≠ 0) →
  ∃ L : ℕ, 0 < L ∧ ∀ w : Fin 13 → Fin (p*L), (∀ i, (w i).val % p = (r i).val) →
    (∃ a : Fin (p*L), ∀ i, p*L ≤ 14*((a.val*(w i).val) % (p*L)) ∧
        p*L ≤ 14*(p*L - ((a.val*(w i).val) % (p*L)))) ∨
    (∃ q : ℕ, 2 ≤ q ∧ q ≤ 7 ∧ q ∣ p*L ∧ ∃ j : Fin 13, ∀ i, i ≠ j → q ∣ (w i).val)

private abbrev Good14 (v : Fin 13 → ℕ) := ∃ t : ℝ, ∀ i, 1/14 ≤ Gap (t*v i)

private theorem omitOne (lower : Holds 12) (v : Fin 13 → ℕ) (hv : ∀ i, 0 < v i)
    (j : Fin 13) : ∃ t : ℝ, ∀ i, i ≠ j → 1/14 ≤ Gap (t*v i) := by
  obtain ⟨t, ht⟩ := lower (fun a => v (j.succAbove a)) (fun a => hv _)
  refine ⟨t, fun i hi => ?_⟩
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
  exact (by norm_num : (1:ℝ)/14 ≤ 1/((12:ℝ)+1)).trans (ht a)

/-- Sufficient *separate* inputs for both archive and geometry.
The quantifier over output speeds in Holds 13 includes common factors and repetitions. -/
theorem fourteen_of_certified_fibers (lower : Holds 12)
    (cutoff : ∀ v : Fin 13 → ℕ, (∀ i, 0 < v i) → Function.Injective v →
      (∀ q : ℕ, (∀ i, q ∣ v i) → q ≤ 1) →
      (¬ ∃ t : ℝ, ∀ i, 1/14 ≤ Gap (t*v i)) → ∑ i, v i ≤ 91^12)
    (cert : ∀ p ∈ archiveGates, ClosesFiber14 p) : FourteenRunners := by
  suffices run : ∀ a (v : Fin 13 → ℕ), v 0 = a → (∀ i, 0 < v i) → Good14 v by
    intro v hv
    norm_num
    exact run _ v rfl hv
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro v h0 hv
    by_contra bad
    have primitive (q : ℕ) (hdiv : ∀ i, q ∣ v i) : q ≤ 1 := by
      by_contra! hq
      let w := fun i => v i / q
      have eqv (i) : w i * q = v i := Nat.div_mul_cancel (hdiv i)
      have hw (i) : 0 < w i := Nat.div_pos (Nat.le_of_dvd (hv i) (hdiv i)) (by omega)
      obtain ⟨t, ht⟩ := ih (w 0) (h0 ▸ Nat.div_lt_self (hv 0) hq) w rfl hw
      apply bad
      refine ⟨t/q, fun i => ?_⟩
      have h : (t / q) * v i = t*w i := by
        rw [← eqv i, Nat.cast_mul]
        field_simp
      simpa only [h] using ht i
    have inj : Function.Injective v := by
      intro i j hij
      by_contra ne
      obtain ⟨t, ht⟩ := omitOne lower v hv i
      apply bad
      refine ⟨t, fun m => ?_⟩
      by_cases hm : m = i
      · simpa only [hm, hij] using ht j (Ne.symm ne)
      · exact ht m hm
    obtain ⟨p, hp, miss⟩ := missing_gate_of_sum v hv (cutoff v hv inj primitive bad)
    have positive : ∀ q ∈ archiveGates, 0 < q := by decide
    have P := positive _ hp
    let r (i : Fin 13) : Fin p := ⟨v i % p, Nat.mod_lt _ P⟩
    have rn (i) : (r i).val ≠ 0 := fun hz =>
      miss ((Nat.dvd_of_mod_eq_zero hz).trans (Finset.dvd_prod_of_mem v (Finset.mem_univ i)))
    obtain ⟨L, hL, lift⟩ := cert p hp r rn
    let b := p*L
    have B : 0 < b := Nat.mul_pos P hL
    let w (i : Fin 13) : Fin b := ⟨v i % b, Nat.mod_lt _ B⟩
    have compatible (i) : (w i).val % p = (r i).val :=
      Nat.mod_mod_of_dvd _ (dvd_mul_right p L)
    rcases lift w compatible with ⟨a, good⟩ | ⟨q, hq, h7, qb, j, rest⟩
    · apply bad
      refine ⟨(a.val:ℝ)/b, fun i => (residue_iff 14 a.val b (v i) (by decide) B).mpr ?_⟩
      simpa only [w, b, Nat.mul_mod_mod] using good i
    · have hd (i) (hi : i ≠ j) : q ∣ v i :=
        (Nat.dvd_mod_iff qb).mp (rest i hi)
      have hj : ¬ q ∣ v j := by
        intro hj
        have all (i) : q ∣ v i := by
          by_cases e : i = j
          · simpa [e] using hj
          · exact hd i e
        have hp := primitive q all
        omega
      obtain ⟨t, ht⟩ := omitOne lower v hv j
      obtain ⟨s, _, hs⟩ := repair_one_exception (n := 14) v j (by omega : 0 < q)
        (by omega) hj hd t ht
      exact bad ⟨s, hs⟩

end LonelyRunner
