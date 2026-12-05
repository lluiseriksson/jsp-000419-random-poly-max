import RandomPoly.LowerBound
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

open scoped BigOperators Classical ENNReal
open Real Complex Finset Filter MeasureTheory

namespace RandomPoly

/-!
# Finite Lévy Maximal Inequality and Infinite Rademacher Product Measure

Proves:
1. The finite Lévy maximal inequality on `Signs L` via an explicit reflection
   involution on first-hitting events (no filtrations or stopping-time measurability).
2. Construction of the infinite product probability measure `rademacherMeasure`
   on `ℕ → Bool` via `Measure.infinitePi`, together with the shifted cylinder
   projection formula connecting finite events on `Signs n` to `rademacherMeasure`.
-/

section LevyMaximal

/-- Partial prefix sum of length `k ≤ L` of a finite ±1 polynomial. -/
def partialPoly (L k : ℕ) (ε : Signs L) (z : ℂ) : ℂ :=
  ∑ j : Fin L, if j.val < k then (sign (ε j) : ℂ) * z ^ (j : ℕ) else 0

/-- Maximum modulus on the unit circle of `partialPoly L k ε`. -/
noncomputable def partialSup (L k : ℕ) (ε : Signs L) : ℝ :=
  sSup ((fun z : ℂ => ‖partialPoly L k ε z‖) '' Metric.sphere (0 : ℂ) 1)

lemma continuous_partialPoly (L k : ℕ) (ε : Signs L) : Continuous (partialPoly L k ε) := by
  unfold partialPoly
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  split_ifs
  · exact continuous_const.mul (continuous_pow j.val)
  · exact continuous_const

lemma bddAbove_partialPoly_sphere (L k : ℕ) (ε : Signs L) :
    BddAbove ((fun z : ℂ => ‖partialPoly L k ε z‖) '' Metric.sphere (0 : ℂ) 1) :=
  ((isCompact_sphere (0 : ℂ) 1).image (continuous_partialPoly L k ε).norm).bddAbove

lemma nonempty_partialPoly_sphere (L k : ℕ) (ε : Signs L) :
    ((fun z : ℂ => ‖partialPoly L k ε z‖) '' Metric.sphere (0 : ℂ) 1).Nonempty :=
  ⟨‖partialPoly L k ε 1‖, 1, by simp, rfl⟩

lemma norm_partialPoly_le_partialSup {L k : ℕ} (ε : Signs L) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖partialPoly L k ε z‖ ≤ partialSup L k ε :=
  le_csSup (bddAbove_partialPoly_sphere L k ε) ⟨z, by simpa using hz, rfl⟩

lemma partialPoly_eq_polyFin (L : ℕ) (ε : Signs L) (z : ℂ) :
    partialPoly L L ε z = polyFin L ε z := by
  unfold partialPoly polyFin trigPoly
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [j.isLt]

lemma partialSup_eq_supModFin (L : ℕ) (ε : Signs L) :
    partialSup L L ε = supModFin L ε := by
  unfold partialSup supModFin
  simp_rw [partialPoly_eq_polyFin]

/-- Reflection involution flipping signs at indices `j ≥ k`. -/
def reflectSigns {L : ℕ} (k : ℕ) (ε : Signs L) : Signs L :=
  fun j => if j.val < k then ε j else !(ε j)

lemma reflectSigns_involutive {L : ℕ} (k : ℕ) (ε : Signs L) :
    reflectSigns k (reflectSigns k ε) = ε := by
  ext j
  unfold reflectSigns
  split_ifs <;> simp

lemma partialPoly_reflectSigns_eq {L k m : ℕ} (hmk : m ≤ k) (ε : Signs L) (z : ℂ) :
    partialPoly L m (reflectSigns k ε) z = partialPoly L m ε z := by
  unfold partialPoly reflectSigns
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjm : j.val < m
  · have hjk : j.val < k := lt_of_lt_of_le hjm hmk
    simp [hjm, hjk]
  · simp [hjm]

lemma partialSup_reflectSigns_eq {L k m : ℕ} (hmk : m ≤ k) (ε : Signs L) :
    partialSup L m (reflectSigns k ε) = partialSup L m ε := by
  unfold partialSup
  simp_rw [partialPoly_reflectSigns_eq hmk]

lemma sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

lemma polyFin_add_reflectSigns {L k : ℕ} (ε : Signs L) (z : ℂ) :
    polyFin L ε z + polyFin L (reflectSigns k ε) z = 2 * partialPoly L k ε z := by
  rw [← partialPoly_eq_polyFin, ← partialPoly_eq_polyFin]
  unfold partialPoly reflectSigns
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [j.isLt, ↓reduceIte]
  split_ifs with hjk
  · ring
  · rw [sign_not]
    push_cast
    ring

/-- Triangle-inequality consequence of reflection:
`2 * partialSup L k ε ≤ supModFin L ε + supModFin L (reflectSigns k ε)`. -/
lemma two_mul_partialSup_le_add_reflect {L k : ℕ} (ε : Signs L) :
    2 * partialSup L k ε ≤ supModFin L ε + supModFin L (reflectSigns k ε) := by
  have hle : partialSup L k ε ≤ (supModFin L ε + supModFin L (reflectSigns k ε)) / 2 := by
    apply csSup_le (nonempty_partialPoly_sphere L k ε)
    rintro _ ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have h2 : 2 * ‖partialPoly L k ε z‖ ≤ supModFin L ε + supModFin L (reflectSigns k ε) := by
      have hnorm2 : 2 * ‖partialPoly L k ε z‖ = ‖2 * partialPoly L k ε z‖ := by
        rw [norm_mul, Complex.norm_ofNat]
      rw [hnorm2, ← polyFin_add_reflectSigns]
      calc ‖polyFin L ε z + polyFin L (reflectSigns k ε) z‖
          ≤ ‖polyFin L ε z‖ + ‖polyFin L (reflectSigns k ε) z‖ := norm_add_le _ _
        _ ≤ supModFin L ε + supModFin L (reflectSigns k ε) :=
            add_le_add (norm_polyFin_le_supModFin ε hz1) (norm_polyFin_le_supModFin _ hz1)
    linarith
  linarith

/-- Finite Lévy maximal inequality on `Signs L`:
`P(∃ k ≤ L, partialSup L k ε > t) ≤ 2 * P(supModFin L ε > t)`. -/
theorem levy_maximal_fin (L : ℕ) (t : ℝ) :
    prob_fin L (fun ε => ∃ k : Fin (L + 1), t < partialSup L k.val ε) ≤
      2 * prob_fin L (fun ε => t < supModFin L ε) := by
  -- First-hitting events A k
  let A : Fin (L + 1) → Signs L → Prop := fun k ε =>
    t < partialSup L k.val ε ∧ ∀ m : ℕ, m < k.val → partialSup L m ε ≤ t
  let S : Fin (L + 1) → Finset (Signs L) := fun k => Finset.univ.filter (A k)
  let G : Finset (Signs L) := Finset.univ.filter (fun ε => t < supModFin L ε)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (L + 1))) S := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ε h1 h2
    rw [Finset.mem_filter] at h1 h2
    have hlt_or : k₁.val < k₂.val ∨ k₂.val < k₁.val :=
      Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt_or with hlt | hgt
    · linarith [h1.2.1, h2.2.2 k₁.val hlt]
    · linarith [h2.2.1, h1.2.2 k₂.val hgt]
  have hunion : Finset.univ.filter (fun ε : Signs L => ∃ k : Fin (L + 1), t < partialSup L k.val ε) ⊆
      Finset.univ.biUnion S := by
    intro ε hε
    rw [Finset.mem_filter] at hε
    have hex : ∃ m : ℕ, m < L + 1 ∧ t < partialSup L m ε := by
      rcases hε.2 with ⟨k, hk⟩
      exact ⟨k.val, k.isLt, hk⟩
    let k0 : ℕ := Nat.find hex
    have hk0_spec : k0 < L + 1 ∧ t < partialSup L k0 ε := Nat.find_spec hex
    rw [Finset.mem_biUnion]
    refine ⟨⟨k0, hk0_spec.1⟩, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hk0_spec.2, fun m hm => ?_⟩
    have hnot := Nat.find_min hex hm
    push Not at hnot
    exact hnot (lt_trans hm hk0_spec.1)
  -- For each k, reflectSigns k preserves A k, so |S k| ≤ 2 * |S k ∩ G|
  have hcard_k : ∀ k : Fin (L + 1), (S k).card ≤ 2 * (S k ∩ G).card := by
    intro k
    have hsub : S k ⊆ (S k ∩ G) ∪ (S k ∩ G).image (reflectSigns k.val) := by
      intro ε hε
      have hA : A k ε := (Finset.mem_filter.mp hε).2
      have h2 := two_mul_partialSup_le_add_reflect (k := k.val) ε
      have hor : t < supModFin L ε ∨ t < supModFin L (reflectSigns k.val ε) := by
        by_contra hboth
        push Not at hboth
        linarith [hA.1, hboth.1, hboth.2]
      rcases hor with h1 | h2'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hε, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)
      · apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨reflectSigns k.val ε, ?_, reflectSigns_involutive k.val ε⟩
        rw [Finset.mem_inter]
        refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [partialSup_reflectSigns_eq (le_refl _)]; exact hA.1
        · intro m hm
          rw [partialSup_reflectSigns_eq hm.le]
          exact hA.2 m hm
    calc (S k).card ≤ ((S k ∩ G) ∪ (S k ∩ G).image (reflectSigns k.val)).card :=
          Finset.card_le_card hsub
      _ ≤ (S k ∩ G).card + ((S k ∩ G).image (reflectSigns k.val)).card := Finset.card_union_le _ _
      _ ≤ (S k ∩ G).card + (S k ∩ G).card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * (S k ∩ G).card := by ring
  -- Sum over k using pairwise disjointness of S k ∩ G ⊆ G
  have hdisj_G : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (L + 1))) (fun k => S k ∩ G) := by
    intro k₁ hk₁ k₂ hk₂ hne
    exact (hdisj hk₁ hk₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsub_G : Finset.univ.biUnion (fun k => S k ∩ G) ⊆ G := by
    intro ε hε
    rw [Finset.mem_biUnion] at hε
    rcases hε with ⟨k, _, hk⟩
    exact (Finset.mem_inter.mp hk).2
  unfold prob_fin
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show (2 : ℝ) * ((Finset.univ.filter (fun ε => t < supModFin L ε)).card : ℝ) =
      ((2 * G.card : ℕ) : ℝ) by push_cast; rfl]
  refine Nat.cast_le.mpr ?_
  calc _ ≤ (Finset.univ.biUnion S).card := by
        apply Finset.card_le_card
        intro ε hε
        exact hunion (by simpa [Finset.mem_filter] using hε)
    _ = ∑ k : Fin (L + 1), (S k).card := Finset.card_biUnion hdisj
    _ ≤ ∑ k : Fin (L + 1), (2 * (S k ∩ G).card) := Finset.sum_le_sum fun k _ => hcard_k k
    _ = 2 * ∑ k : Fin (L + 1), (S k ∩ G).card := (Finset.mul_sum _ _ _).symm
    _ = 2 * (Finset.univ.biUnion (fun k => S k ∩ G)).card := by
        rw [Finset.card_biUnion hdisj_G]
    _ ≤ 2 * G.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub_G)

end LevyMaximal

section RademacherMeasure

/-- Fair Bernoulli(1/2) probability measure on `Bool`. -/
noncomputable def bernoulliHalf : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure bernoulliHalf where
  measure_univ := by
    unfold bernoulliHalf
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1

lemma bernoulliHalf_singleton (b : Bool) : bernoulliHalf {b} = 1 / 2 := by
  unfold bernoulliHalf
  cases b <;> simp

/-- Infinite product probability measure of i.i.d. uniform Rademacher signs on `ℕ → Bool`. -/
noncomputable def rademacherMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => bernoulliHalf)

instance : IsProbabilityMeasure rademacherMeasure := by
  unfold rademacherMeasure
  infer_instance

/-- Shifted cylinder projection: any finite event depending on coordinates
`m, m + 1, ..., m + n - 1` has `rademacherMeasure` equal to `ENNReal.ofReal (prob_fin n P)`. -/
theorem rademacherMeasure_shift_cylinder (m n : ℕ) (P : Signs n → Prop) :
    rademacherMeasure {ω : ℕ → Bool | P (fun k : Fin n => ω (m + k.val))} =
      ENNReal.ofReal (prob_fin n P) := by
  let idxSet : Finset ℕ := Finset.image (fun k : Fin n => m + k.val) Finset.univ
  have hidx_card : idxSet.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by omega)),
      Finset.card_univ, Fintype.card_fin]
  let cyl : Signs n → Set (ℕ → Bool) := fun ε =>
    Set.pi (idxSet : Set ℕ) (fun i =>
      if h : m ≤ i ∧ i < m + n then {ε ⟨i - m, by omega⟩} else Set.univ)
  have hset_eq : {ω : ℕ → Bool | P (fun k : Fin n => ω (m + k.val))} =
      ⋃ ε ∈ Finset.univ.filter P, cyl ε := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hP
      refine ⟨fun k : Fin n => ω (m + k.val), hP, ?_⟩
      intro i hi
      simp only [Finset.mem_coe, idxSet, Finset.mem_image, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨k, rfl⟩
      have hcond : m ≤ m + k.val ∧ m + k.val < m + n := ⟨Nat.le_add_right m k.val, by omega⟩
      dsimp only
      rw [dif_pos hcond]
      simp
    · rintro ⟨ε, hP, hmem⟩
      have heq : (fun k : Fin n => ω (m + k.val)) = ε := by
        ext k
        have hi : m + k.val ∈ (idxSet : Set ℕ) := by
          simp only [Finset.mem_coe, idxSet, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨k, rfl⟩
        have hk := hmem (m + k.val) hi
        have hcond : m ≤ m + k.val ∧ m + k.val < m + n := ⟨Nat.le_add_right m k.val, by omega⟩
        dsimp only at hk
        rw [dif_pos hcond] at hk
        have hsub : (⟨m + k.val - m, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        simpa [hsub] using hk
      rwa [heq]
  have hmeas_cyl : ∀ ε : Signs n, MeasurableSet (cyl ε) := fun ε =>
    MeasurableSet.pi idxSet.countable_toSet fun _ _ => MeasurableSet.of_discrete
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter P : Set (Signs n)) cyl := by
    intro ε₁ _ ε₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    ext k
    have hi : m + k.val ∈ (idxSet : Set ℕ) := by
      simp only [Finset.mem_coe, idxSet, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨k, rfl⟩
    have hcond : m ≤ m + k.val ∧ m + k.val < m + n := ⟨Nat.le_add_right m k.val, by omega⟩
    have hk1 := h1 (m + k.val) hi
    have hk2 := h2 (m + k.val) hi
    dsimp only at hk1 hk2
    rw [dif_pos hcond] at hk1 hk2
    have hsub : (⟨m + k.val - m, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    simp only [hsub, Set.mem_singleton_iff] at hk1 hk2
    rw [← hk1, hk2]
  have hcyl_meas : ∀ ε : Signs n, rademacherMeasure (cyl ε) = (1 / 2 : ℝ≥0∞) ^ n := by
    intro ε
    unfold rademacherMeasure cyl
    rw [Measure.infinitePi_pi (fun _ : ℕ => bernoulliHalf) (fun _ _ => MeasurableSet.of_discrete)]
    have hterm : ∀ i ∈ idxSet,
        bernoulliHalf (if h : m ≤ i ∧ i < m + n then {ε ⟨i - m, by omega⟩} else Set.univ) =
          (1 / 2 : ℝ≥0∞) := by
      intro i hi
      simp only [idxSet, Finset.mem_image, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨k, rfl⟩
      have hcond : m ≤ m + k.val ∧ m + k.val < m + n := ⟨Nat.le_add_right m k.val, by omega⟩
      rw [dif_pos hcond, bernoulliHalf_singleton]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, hidx_card]
  rw [hset_eq, measure_biUnion_finset hdisj (fun ε _ => hmeas_cyl ε)]
  simp_rw [hcyl_meas]
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold prob_fin
  rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, one_div, div_eq_mul_inv, ENNReal.inv_pow]

/-- Measure bound on the maximal fluctuation of partial sums in a block `[m, m + L]`:
the probability under `rademacherMeasure` that some `n ∈ [m, m + L]` satisfies
`sup_{|z|=1} ‖∑_{k ∈ [m, n)} ε_k z^k‖ > t` is at most
`ENNReal.ofReal (2 * prob_fin L (fun ε => t < supModFin L ε))`. -/
lemma rademacherMeasure_block_fluctuation_le (m L : ℕ) (t : ℝ) :
    rademacherMeasure {ω : ℕ → Bool | ∃ k : Fin (L + 1),
        t < partialSup L k.val (fun j : Fin L => ω (m + j.val))} ≤
      ENNReal.ofReal (2 * prob_fin L (fun ε => t < supModFin L ε)) := by
  rw [rademacherMeasure_shift_cylinder m L (fun ε => ∃ k : Fin (L + 1), t < partialSup L k.val ε)]
  exact ENNReal.ofReal_le_ofReal (levy_maximal_fin L t)

end RademacherMeasure

end RandomPoly
