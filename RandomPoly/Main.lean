import RandomPoly.LevyBorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed

open scoped BigOperators Classical ENNReal
open Real Complex Finset Filter MeasureTheory RandomPoly

namespace Erdos523

/-!
# Erdős Problem #523 (Salem–Zygmund 1954 / Halász 1973)

Let `f_n(z) = ∑_{k=0}^n ε_k z^k` be a random polynomial with i.i.d. uniform
coefficients `ε_k ∈ {-1, +1}`. We prove that, almost surely,
`max_{|z|=1} |f_n(z)| = (1 + o(1)) √(n log n)`,
and in particular there exists a constant `C > 0` (namely `C = 1`) such that
`max_{|z|=1} |f_n(z)| / √(n log n) → C` almost surely as `n → ∞`.
-/

/-- The random ±1 polynomial of degree `n`: `f_n(z) = ∑_{k=0}^n ε_k z^k`. -/
def randomPoly (n : ℕ) (ω : ℕ → Bool) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (sign (ω k) : ℂ) * z ^ k

/-- The maximum modulus of `f_n(z)` on the unit circle `{z ∈ ℂ : ‖z‖ = 1}`. -/
noncomputable def maxModulus (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  sSup ((fun z : ℂ => ‖randomPoly n ω z‖) '' Metric.sphere (0 : ℂ) 1)

lemma randomPoly_eq_polyFin (n : ℕ) (ω : ℕ → Bool) (z : ℂ) :
    randomPoly n ω z = polyFin (n + 1) (fun k : Fin (n + 1) => ω k.val) z := by
  unfold randomPoly polyFin trigPoly
  refine Finset.sum_congr rfl fun k hk => ?_
  have hlt : k < n + 1 := Finset.mem_range.mp hk
  simp [hlt]

lemma maxModulus_eq_supModFin (n : ℕ) (ω : ℕ → Bool) :
    maxModulus n ω = supModFin (n + 1) (fun k : Fin (n + 1) => ω k.val) := by
  unfold maxModulus supModFin
  simp_rw [randomPoly_eq_polyFin]

/-- The maximum modulus `maxModulus n ω` is genuinely attained on the unit circle. -/
lemma exists_mem_sphere_norm_eq_maxModulus (n : ℕ) (ω : ℕ → Bool) :
    ∃ z ∈ Metric.sphere (0 : ℂ) 1, ‖randomPoly n ω z‖ = maxModulus n ω := by
  have hcont : Continuous (fun z : ℂ => ‖randomPoly n ω z‖) := by
    have heq : (fun z : ℂ => ‖randomPoly n ω z‖) =
        fun z => ‖polyFin (n + 1) (fun k : Fin (n + 1) => ω k.val) z‖ := by
      ext z; rw [randomPoly_eq_polyFin]
    rw [heq]
    exact (continuous_polyFin _ _).norm
  have hcomp : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨z₀, hz₀, le_antisymm ?_ ?_⟩
  · exact le_csSup (hcomp.image hcont).bddAbove ⟨z₀, hz₀, rfl⟩
  · apply csSup_le (hne.image _)
    rintro _ ⟨z, hz, rfl⟩
    exact hmax hz

/-- Difference bound for `maxModulus`: if `m ≤ n ≤ m + L`, then
`|maxModulus n ω - maxModulus m ω| ≤ partialSup L (n - m) (fun j => ω ((m + 1) + j))`. -/
lemma abs_maxModulus_sub_le {m n L : ℕ} (hmn : m ≤ n) (hnL : n ≤ m + L) (ω : ℕ → Bool) :
    |maxModulus n ω - maxModulus m ω| ≤
      partialSup L (n - m) (fun j : Fin L => ω ((m + 1) + j.val)) := by
  have hdiff : ∀ z : ℂ, ‖z‖ = 1 →
      ‖randomPoly n ω z - randomPoly m ω z‖ ≤
        partialSup L (n - m) (fun j : Fin L => ω ((m + 1) + j.val)) := by
    intro z hz
    have hsub : randomPoly n ω z - randomPoly m ω z =
        z ^ (m + 1) * partialPoly L (n - m) (fun j : Fin L => ω ((m + 1) + j.val)) z := by
      unfold randomPoly partialPoly
      have hsplit : ∑ k ∈ Finset.range (n + 1), (sign (ω k) : ℂ) * z ^ k =
          (∑ k ∈ Finset.range (m + 1), (sign (ω k) : ℂ) * z ^ k) +
          ∑ k ∈ Finset.Ico (m + 1) (n + 1), (sign (ω k) : ℂ) * z ^ k := by
        rw [Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hmn 1)]
      rw [hsplit, add_sub_cancel_left, Finset.mul_sum]
      have hIco : ∑ k ∈ Finset.Ico (m + 1) (n + 1), (sign (ω k) : ℂ) * z ^ k =
          ∑ j ∈ Finset.range (n - m), (sign (ω ((m + 1) + j)) : ℂ) * z ^ ((m + 1) + j) := by
        have hlen : (m + 1) + (n - m) = n + 1 := by omega
        rw [← hlen, Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
      rw [hIco]
      have hfilt : ∑ j : Fin L, z ^ (m + 1) *
          (if j.val < n - m then (sign (ω ((m + 1) + j.val)) : ℂ) * z ^ j.val else 0) =
          ∑ j ∈ Finset.range (n - m), z ^ (m + 1) *
            ((sign (ω ((m + 1) + j)) : ℂ) * z ^ j) := by
        rw [← Finset.sum_range (fun j : ℕ => z ^ (m + 1) *
          (if j < n - m then (sign (ω ((m + 1) + j)) : ℂ) * z ^ j else 0))]
        have hnmL : n - m ≤ L := by omega
        rw [← Finset.sum_range_add_sum_Ico _ hnmL]
        have hzero : ∑ j ∈ Finset.Ico (n - m) L, z ^ (m + 1) *
            (if j < n - m then (sign (ω ((m + 1) + j)) : ℂ) * z ^ j else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hge : ¬ j < n - m := not_lt.mpr (Finset.mem_Ico.mp hj).1
          simp [hge]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [Finset.mem_range.mp hj]
      rw [hfilt]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    rw [hsub, norm_mul, norm_pow, hz, one_pow, one_mul]
    exact norm_partialPoly_le_partialSup _ hz
  have h1 : maxModulus n ω ≤ maxModulus m ω +
      partialSup L (n - m) (fun j : Fin L => ω ((m + 1) + j.val)) := by
    rw [maxModulus_eq_supModFin, supModFin_le_iff]
    intro z hz
    rw [← randomPoly_eq_polyFin]
    calc ‖randomPoly n ω z‖ = ‖randomPoly m ω z + (randomPoly n ω z - randomPoly m ω z)‖ := by ring_nf
      _ ≤ ‖randomPoly m ω z‖ + ‖randomPoly n ω z - randomPoly m ω z‖ := norm_add_le _ _
      _ ≤ maxModulus m ω + partialSup L (n - m) (fun j : Fin L => ω ((m + 1) + j.val)) := by
          apply add_le_add _ (hdiff z hz)
          rw [randomPoly_eq_polyFin, maxModulus_eq_supModFin]
          exact norm_polyFin_le_supModFin _ hz
  have h2 : maxModulus m ω ≤ maxModulus n ω +
      partialSup L (n - m) (fun j : Fin L => ω ((m + 1) + j.val)) := by
    rw [maxModulus_eq_supModFin, supModFin_le_iff]
    intro z hz
    rw [← randomPoly_eq_polyFin]
    calc ‖randomPoly m ω z‖ = ‖randomPoly n ω z - (randomPoly n ω z - randomPoly m ω z)‖ := by ring_nf
      _ ≤ ‖randomPoly n ω z‖ + ‖randomPoly n ω z - randomPoly m ω z‖ := norm_sub_le _ _
      _ ≤ maxModulus n ω + partialSup L (n - m) (fun j : Fin L => ω ((m + 1) + j.val)) := by
          apply add_le_add _ (hdiff z hz)
          rw [randomPoly_eq_polyFin, maxModulus_eq_supModFin]
          exact norm_polyFin_le_supModFin _ hz
  rw [abs_le]
  constructor <;> linarith

/-- Geometric series summability in `ℝ≥0∞` for `ENNReal.ofReal (C * q^r)` when `0 ≤ q < 1`. -/
lemma tsum_ofReal_geometric_ne_top {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' r : ℕ, ENNReal.ofReal (C * q ^ r)) ≠ ⊤ := by
  have hsum : Summable (fun r : ℕ => C * q ^ r) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have hnn : ∀ r : ℕ, 0 ≤ C * q ^ r := fun r => by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  exact ENNReal.ofReal_ne_top

/-- Deterministic ratio estimate inside a good geometric block `[m, m + L]`. -/
private lemma ratio_bound_of_good_block {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hη_eq : η = (ε / 16) ^ 2) {m n L : ℕ} (hm10 : 10 ≤ m) (hL1 : 1 ≤ L)
    (hmn : m ≤ n) (hn_lt : n < m + L) (hL_le : (L : ℝ) ≤ 2 * η * (m : ℝ))
    (hlog_n_le : Real.log (n : ℝ) ≤ (1 + η) * Real.log (m : ℝ))
    (hlog_m1_le : Real.log ((m + 1 : ℕ) : ℝ) ≤ (1 + η) * Real.log (m : ℝ))
    (ω : ℕ → Bool)
    (hgood_up : maxModulus m ω ≤ (1 + ε / 4) * Real.sqrt (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)))
    (hgood_lo : (1 - 2 * (ε / 8)) * Real.sqrt (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤ maxModulus m ω)
    (hgood_fl : ∀ k : Fin (L + 1),
      partialSup L k.val (fun j : Fin L => ω ((m + 1) + j.val)) ≤
        2 * Real.sqrt ((L : ℝ) * Real.log (L : ℝ))) :
    |maxModulus n ω / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1| ≤ ε := by
  have hη0 : 0 < η := by rw [hη_eq]; positivity
  have hη_small : η ≤ 1 / 4096 := by rw [hη_eq]; nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hlog_m_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hden_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by positivity
  set S_r : ℝ := Real.sqrt ((m : ℝ) * Real.log (m : ℝ))
  set S_r1 : ℝ := Real.sqrt (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))
  set S_n : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hSr_pos : 0 < S_r := by positivity
  have hSr_le_Sn : S_r ≤ S_n := by
    apply Real.sqrt_le_sqrt
    have hn_ge : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact mul_le_mul hn_ge (Real.log_le_log hm_pos hn_ge) hlog_m_pos.le (by positivity)
  have hSr_le_Sr1 : S_r ≤ S_r1 := by
    apply Real.sqrt_le_sqrt
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul hle (Real.log_le_log hm_pos hle) hlog_m_pos.le (by positivity)
  have hcoef_eta : (1 + 2 * η) * (1 + η) ≤ (1 + ε / 8) ^ 2 := by
    have hη_le_e : η ≤ ε / 64 := by rw [hη_eq]; nlinarith
    have h1 : (1 + 2 * η) * (1 + η) = 1 + 3 * η + 2 * η ^ 2 := by ring
    have h2 : (1 + ε / 8) ^ 2 = 1 + ε / 4 + ε ^ 2 / 64 := by ring
    have h3 : η ^ 2 ≤ η := by
      rw [sq]; exact mul_le_of_le_one_left hη0.le (by linarith)
    linarith [sq_nonneg ε]
  have hmL_ratio : ((m + L : ℕ) : ℝ) ≤ (1 + 2 * η) * (m : ℝ) := by
    push_cast; linarith
  have hSn_le : S_n ≤ (1 + ε / 8) * S_r := by
    have hn_le : (n : ℝ) ≤ (1 + 2 * η) * (m : ℝ) :=
      (by exact_mod_cast hn_lt.le : (n : ℝ) ≤ ((m + L : ℕ) : ℝ)).trans hmL_ratio
    have hmul : (n : ℝ) * Real.log (n : ℝ) ≤
        ((1 + 2 * η) * (1 + η)) * ((m : ℝ) * Real.log (m : ℝ)) := by
      have := mul_le_mul hn_le hlog_n_le hlog_n_pos.le (by positivity)
      linarith
    have hsq : (n : ℝ) * Real.log (n : ℝ) ≤ (1 + ε / 8) ^ 2 * ((m : ℝ) * Real.log (m : ℝ)) :=
      hmul.trans (mul_le_mul_of_nonneg_right hcoef_eta (by positivity))
    calc S_n ≤ Real.sqrt ((1 + ε / 8) ^ 2 * ((m : ℝ) * Real.log (m : ℝ))) :=
          Real.sqrt_le_sqrt hsq
      _ = (1 + ε / 8) * S_r := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hSr1_le : S_r1 ≤ (1 + ε / 8) * S_r := by
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ (1 + 2 * η) * (m : ℝ) :=
      (by exact_mod_cast (by omega : m + 1 ≤ m + L) : ((m + 1 : ℕ) : ℝ) ≤ ((m + L : ℕ) : ℝ)).trans hmL_ratio
    have hmul : ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) ≤
        ((1 + 2 * η) * (1 + η)) * ((m : ℝ) * Real.log (m : ℝ)) := by
      have := mul_le_mul h1 hlog_m1_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1))) (by positivity)
      linarith
    have hsq : ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) ≤
        (1 + ε / 8) ^ 2 * ((m : ℝ) * Real.log (m : ℝ)) :=
      hmul.trans (mul_le_mul_of_nonneg_right hcoef_eta (by positivity))
    calc S_r1 ≤ Real.sqrt ((1 + ε / 8) ^ 2 * ((m : ℝ) * Real.log (m : ℝ))) :=
          Real.sqrt_le_sqrt hsq
      _ = (1 + ε / 8) * S_r := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hfluct : |maxModulus n ω - maxModulus m ω| ≤ (ε / 4) * S_r := by
    have hdiff := abs_maxModulus_sub_le hmn hn_lt.le ω
    have hk_lt : n - m < L + 1 := by omega
    have hgood_k := hgood_fl ⟨n - m, hk_lt⟩
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    have hL_le_m : (L : ℝ) ≤ (m : ℝ) :=
      hL_le.trans (mul_le_of_le_one_left hm_pos.le (by linarith))
    have hlog_L_le : Real.log (L : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log hL_pos hL_le_m
    have h2sqrt : 2 * Real.sqrt ((L : ℝ) * Real.log (L : ℝ)) ≤ (ε / 4) * S_r := by
      have hLlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL1)
      have hmul : (L : ℝ) * Real.log (L : ℝ) ≤ (2 * η) * ((m : ℝ) * Real.log (m : ℝ)) := by
        have := mul_le_mul hL_le hlog_L_le hLlog_nn (by positivity)
        linarith
      have hcoef : 4 * (2 * η) ≤ (ε / 4) ^ 2 := by
        rw [hη_eq]; have : 0 ≤ ε ^ 2 := sq_nonneg ε; linarith
      have hsq : 4 * ((L : ℝ) * Real.log (L : ℝ)) ≤
          (ε / 4) ^ 2 * ((m : ℝ) * Real.log (m : ℝ)) := by
        calc 4 * ((L : ℝ) * Real.log (L : ℝ))
            ≤ 4 * ((2 * η) * ((m : ℝ) * Real.log (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hmul (by norm_num)
          _ = (4 * (2 * η)) * ((m : ℝ) * Real.log (m : ℝ)) := by ring
          _ ≤ (ε / 4) ^ 2 * ((m : ℝ) * Real.log (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
      calc 2 * Real.sqrt ((L : ℝ) * Real.log (L : ℝ))
          = Real.sqrt (4 * ((L : ℝ) * Real.log (L : ℝ))) := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
              have : Real.sqrt 4 = 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              rw [this]
        _ ≤ Real.sqrt ((ε / 4) ^ 2 * ((m : ℝ) * Real.log (m : ℝ))) := Real.sqrt_le_sqrt hsq
        _ = (ε / 4) * S_r := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    exact hdiff.trans (hgood_k.trans h2sqrt)
  have hfluct_bounds := abs_le.mp hfluct
  have hup_n : maxModulus n ω ≤ (1 + ε) * S_n := by
    have h1 : maxModulus m ω ≤ (1 + ε / 4) * ((1 + ε / 8) * S_r) :=
      hgood_up.trans (mul_le_mul_of_nonneg_left hSr1_le (by linarith))
    have h2 : maxModulus n ω ≤ ((1 + ε / 4) * (1 + ε / 8) + ε / 4) * S_r := by linarith
    have h3 : (1 + ε / 4) * (1 + ε / 8) + ε / 4 ≤ 1 + ε := by
      have hid : (1 + ε) - ((1 + ε / 4) * (1 + ε / 8) + ε / 4) = ε * (3 / 8 - ε / 32) := by ring
      have hpos : 0 ≤ ε * (3 / 8 - ε / 32) := mul_nonneg hε0.le (by linarith)
      linarith
    calc maxModulus n ω ≤ ((1 + ε / 4) * (1 + ε / 8) + ε / 4) * S_r := h2
      _ ≤ (1 + ε) * S_r := mul_le_mul_of_nonneg_right h3 hSr_pos.le
      _ ≤ (1 + ε) * S_n := mul_le_mul_of_nonneg_left hSr_le_Sn (by linarith)
  have hlo_n : (1 - ε) * S_n ≤ maxModulus n ω := by
    have h1 : (1 - ε / 4) * S_r ≤ maxModulus m ω := by
      have hcoef_eq : (1 - 2 * (ε / 8)) = 1 - ε / 4 := by ring
      rw [hcoef_eq] at hgood_lo
      exact (mul_le_mul_of_nonneg_left hSr_le_Sr1 (by linarith)).trans hgood_lo
    have h2 : (1 - ε / 2) * S_r ≤ maxModulus n ω := by linarith
    have h3 : (1 - ε) * (1 + ε / 8) ≤ 1 - ε / 2 := by
      have hid : (1 - ε / 2) - (1 - ε) * (1 + ε / 8) = ε * (3 / 8 + ε / 8) := by ring
      have hpos : 0 ≤ ε * (3 / 8 + ε / 8) := mul_nonneg hε0.le (by linarith)
      linarith
    calc (1 - ε) * S_n ≤ (1 - ε) * ((1 + ε / 8) * S_r) :=
          mul_le_mul_of_nonneg_left hSn_le (by linarith)
      _ = ((1 - ε) * (1 + ε / 8)) * S_r := by ring
      _ ≤ (1 - ε / 2) * S_r := mul_le_mul_of_nonneg_right h3 hSr_pos.le
      _ ≤ maxModulus n ω := h2
  rw [abs_le]
  constructor
  · have : (1 - ε) ≤ maxModulus n ω / S_n := (le_div_iff₀ hden_pos).mpr hlo_n
    linarith
  · have : maxModulus n ω / S_n ≤ 1 + ε := (div_le_iff₀ hden_pos).mpr hup_n
    linarith

/-- Existence of a threshold `R₀` above which the geometric sequence `seq r = ⌊(1 + η)^r⌋`
and block lengths `L r = seq (r + 1) - seq r` satisfy all size and log-ratio bounds. -/
private lemma geom_block_exists {η : ℝ} (hη0 : 0 < η) (hη_small : η ≤ 1 / 4096)
    (N_up N_lo N_fl : ℕ) :
    ∃ R₀ : ℕ, ∀ r ≥ R₀,
      let seq : ℕ → ℕ := fun k => Nat.floor ((1 + η) ^ k)
      let L : ℕ → ℕ := fun k => seq (k + 1) - seq k
      (1 / 2) * (1 + η) ^ r ≤ (seq r : ℝ) ∧
      (seq r : ℝ) ≤ (1 + η) ^ r ∧
      (η / 2) * (1 + η) ^ r ≤ (L r : ℝ) ∧
      (L r : ℝ) ≤ 2 * η * (seq r : ℝ) ∧
      max N_up N_lo ≤ seq r + 1 ∧
      N_fl ≤ L r ∧
      seq r < seq (r + 1) ∧
      (seq (r + 1) : ℝ) ≤ (1 + 2 * η) * (seq r : ℝ) ∧
      10 ≤ seq r ∧
      1 ≤ L r ∧
      Real.log ((1 + 2 * η) * (1 + η) ^ r) ≤ (1 + η) * Real.log ((1 / 2) * (1 + η) ^ r) := by
  have h1η : 1 < 1 + η := by linarith
  have htend_pow : Tendsto (fun r : ℕ => (1 + η) ^ r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h1η
  have h1 := htend_pow.eventually_ge_atTop ((max (max N_up N_lo) 10 : ℝ) + 2)
  have h2 : ∀ᶠ r : ℕ in atTop, (max N_fl 10 : ℝ) + 2 ≤ (η / 2) * (1 + η) ^ r := by
    filter_upwards [htend_pow.eventually_ge_atTop (((max N_fl 10 : ℝ) + 2) / (η / 2))] with r hr
    have := (div_le_iff₀ (by positivity : 0 < η / 2)).mp hr
    linarith
  have h3 := htend_pow.eventually_ge_atTop (16 / η)
  have h5 : ∀ᶠ r : ℕ in atTop,
      Real.log ((1 + 2 * η) * (1 + η) ^ r) ≤ (1 + η) * Real.log ((1 / 2) * (1 + η) ^ r) := by
    have hlog_tend : Tendsto (fun r : ℕ => Real.log ((1 / 2) * (1 + η) ^ r)) atTop atTop :=
      Real.tendsto_log_atTop.comp (htend_pow.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hlog_tend.eventually_ge_atTop (Real.log (2 * (1 + 2 * η)) / η + 1),
      htend_pow.eventually_ge_atTop 4] with r hlog hr4
    have hpos1 : 0 < (1 / 2) * (1 + η) ^ r := by positivity
    have hpos2 : 0 < 2 * (1 + 2 * η) := by positivity
    have hmul_eq : (1 + 2 * η) * (1 + η) ^ r = (2 * (1 + 2 * η)) * ((1 / 2) * (1 + η) ^ r) := by ring
    rw [hmul_eq, Real.log_mul hpos2.ne' hpos1.ne']
    have hη_log : Real.log (2 * (1 + 2 * η)) ≤ η * Real.log ((1 / 2) * (1 + η) ^ r) := by
      have := (div_le_iff₀ hη0).mp (by linarith : Real.log (2 * (1 + 2 * η)) / η ≤ Real.log ((1 / 2) * (1 + η) ^ r))
      linarith
    linarith
  have hall : ∀ᶠ r : ℕ in atTop,
      (max (max N_up N_lo) 10 : ℝ) + 2 ≤ (1 + η) ^ r ∧
      (max N_fl 10 : ℝ) + 2 ≤ (η / 2) * (1 + η) ^ r ∧
      (16 / η : ℝ) ≤ (1 + η) ^ r ∧
      Real.log ((1 + 2 * η) * (1 + η) ^ r) ≤ (1 + η) * Real.log ((1 / 2) * (1 + η) ^ r) := by
    filter_upwards [h1, h2, h3, h5] with r a b c d
    exact ⟨a, b, c, d⟩
  rw [Filter.eventually_atTop] at hall
  obtain ⟨R₀, hR₀⟩ := hall
  refine ⟨R₀, fun r hr => ?_⟩
  dsimp only
  set seq : ℕ → ℕ := fun k => Nat.floor ((1 + η) ^ k)
  set L : ℕ → ℕ := fun k => seq (k + 1) - seq k
  obtain ⟨hbig, hLbig, h16, hlog_ratio⟩ := hR₀ r hr
  have hpow_pos : 0 < (1 + η) ^ r := by positivity
  have hseq_le : (seq r : ℝ) ≤ (1 + η) ^ r := Nat.floor_le hpow_pos.le
  have hseq_gt : (1 + η) ^ r - 1 < (seq r : ℝ) := by
    have := Nat.lt_floor_add_one ((1 + η) ^ r)
    linarith
  have hseq_half : (1 / 2) * (1 + η) ^ r ≤ (seq r : ℝ) := by
    have : (10 : ℝ) ≤ (max (max N_up N_lo) 10 : ℝ) := by exact_mod_cast le_max_right _ 10
    linarith
  have hseq1_le : (seq (r + 1) : ℝ) ≤ (1 + η) ^ (r + 1) := Nat.floor_le (by positivity)
  have hseq1_gt : (1 + η) ^ (r + 1) - 1 < (seq (r + 1) : ℝ) := by
    have := Nat.lt_floor_add_one ((1 + η) ^ (r + 1))
    linarith
  have hη_pow : 16 ≤ η * (1 + η) ^ r := by
    have := (div_le_iff₀ hη0).mp h16
    linarith
  have hpow_succ : (1 + η) ^ (r + 1) = (1 + η) * (1 + η) ^ r := by
    rw [pow_succ, mul_comm]
  have hseq_lt : seq r < seq (r + 1) := by
    have hreal : (seq r : ℝ) < (seq (r + 1) : ℝ) := by nlinarith
    exact_mod_cast hreal
  have hL_cast : (L r : ℝ) = (seq (r + 1) : ℝ) - (seq r : ℝ) :=
    Nat.cast_sub hseq_lt.le
  have hL_ge : (η / 2) * (1 + η) ^ r ≤ (L r : ℝ) := by
    rw [hL_cast]; nlinarith
  have hL_le : (L r : ℝ) ≤ 2 * η * (seq r : ℝ) := by
    rw [hL_cast]
    have h1' : (seq (r + 1) : ℝ) - (seq r : ℝ) ≤ η * (1 + η) ^ r + 1 := by nlinarith
    have h2' : η * (1 + η) ^ r + 1 ≤ 2 * η * ((1 + η) ^ r - 1) := by nlinarith
    nlinarith
  have hN_up_lo : max N_up N_lo ≤ seq r + 1 := by
    have hcast1 : ((max N_up N_lo : ℕ) : ℝ) = max (N_up : ℝ) (N_lo : ℝ) := Nat.cast_max N_up N_lo
    have hle1 : max (N_up : ℝ) (N_lo : ℝ) ≤ max (max (N_up : ℝ) (N_lo : ℝ)) 10 := le_max_left _ _
    have hlt1 : ((max N_up N_lo : ℕ) : ℝ) < ((seq r + 1 : ℕ) : ℝ) := by
      rw [hcast1]; push_cast; linarith
    exact Nat.le_of_lt (by exact_mod_cast hlt1)
  have hN_fl_le : N_fl ≤ L r := by
    have : (N_fl : ℝ) ≤ (max N_fl 10 : ℝ) := by exact_mod_cast le_max_left _ 10
    have : (N_fl : ℝ) ≤ (L r : ℝ) := by linarith
    exact_mod_cast this
  have hseq1_ratio : (seq (r + 1) : ℝ) ≤ (1 + 2 * η) * (seq r : ℝ) := by
    linarith [hL_cast, hL_le]
  have h10 : 10 ≤ seq r := by
    have : (10 : ℝ) ≤ (max (max N_up N_lo) 10 : ℝ) := by exact_mod_cast le_max_right _ 10
    have : (10 : ℝ) < (seq r : ℝ) := by linarith
    exact Nat.le_of_lt (by exact_mod_cast this)
  have hL1 : 1 ≤ L r := by dsimp only [L]; omega
  exact ⟨hseq_half, hseq_le, hL_ge, hL_le, hN_up_lo, hN_fl_le, hseq_lt, hseq1_ratio, h10, hL1, hlog_ratio⟩

/-- For every fixed `0 < ε ≤ 1 / 4`, almost surely eventually
`|maxModulus n ω / √(n log n) - 1| ≤ ε`. -/
theorem ae_eventually_abs_ratio_sub_one_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∀ᵐ ω ∂rademacherMeasure, ∀ᶠ n : ℕ in atTop,
      |maxModulus n ω / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1| ≤ ε := by
  set η : ℝ := (ε / 16) ^ 2
  have hη0 : 0 < η := by positivity
  have hη_small : η ≤ 1 / 4096 := by dsimp only [η]; nlinarith
  have h1η : 1 < 1 + η := by linarith
  obtain ⟨N_up, hN_up⟩ := upper_bound_prob (δ := ε / 4) (by linarith) (by linarith)
  obtain ⟨N_fl, hN_fl⟩ := upper_bound_prob (δ := 1) (by norm_num) (le_refl 1)
  obtain ⟨N_lo, hN_lo⟩ := lower_bound_prob (δ := ε / 8) (by linarith) (by linarith)
  let seq : ℕ → ℕ := fun r => Nat.floor ((1 + η) ^ r)
  let L : ℕ → ℕ := fun r => seq (r + 1) - seq r
  have htend_pow : Tendsto (fun r : ℕ => (1 + η) ^ r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h1η
  obtain ⟨R₀, hseq_props⟩ := geom_block_exists hη0 hη_small N_up N_lo N_fl
  -- Define bad events for r ≥ R₀
  let E_up : ℕ → Set (ℕ → Bool) := fun r =>
    {ω | (1 + ε / 4) * Real.sqrt (((seq r + 1 : ℕ) : ℝ) * Real.log ((seq r + 1 : ℕ) : ℝ)) <
      maxModulus (seq r) ω}
  let E_lo : ℕ → Set (ℕ → Bool) := fun r =>
    {ω | maxModulus (seq r) ω <
      (1 - 2 * (ε / 8)) * Real.sqrt (((seq r + 1 : ℕ) : ℝ) * Real.log ((seq r + 1 : ℕ) : ℝ))}
  let E_fl : ℕ → Set (ℕ → Bool) := fun r =>
    {ω | ∃ k : Fin (L r + 1),
      2 * Real.sqrt ((L r : ℝ) * Real.log (L r : ℝ)) <
        partialSup (L r) k.val (fun j : Fin (L r) => ω ((seq r + 1) + j.val))}
  let Bad : ℕ → Set (ℕ → Bool) := fun r =>
    if r < R₀ then ∅ else E_up r ∪ E_lo r ∪ E_fl r
  -- Summability of rademacherMeasure (Bad r)
  set c_exp : ℝ := ε ^ 2 / 512
  have hc_pos : 0 < c_exp := by positivity
  set q : ℝ := (1 + η) ^ (-c_exp)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    dsimp only [q]
    have h1 : (1 + η) ^ (-c_exp) < (1 + η) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt h1η (by linarith)
    simpa using h1
  set C_tot : ℝ := (1 / 2 : ℝ) ^ (-c_exp) + (1 / 2 : ℝ) ^ (-c_exp) + 2 * (η / 2) ^ (-c_exp)
  have hC_nn : 0 ≤ C_tot := by positivity
  have hmeas_le : ∀ r : ℕ, rademacherMeasure (Bad r) ≤ ENNReal.ofReal (C_tot * q ^ r) := by
    intro r
    dsimp only [Bad]
    split_ifs with hlt
    · simp
    · have hr : R₀ ≤ r := not_lt.mp hlt
      obtain ⟨hseq_half, _, hL_ge, _, hN_up_lo, hN_fl_le, _, _, h10, hL1, _⟩ := hseq_props r hr
      have hseq1_ge1 : (1 : ℝ) ≤ ((seq r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ seq r + 1)
      have hL_ge1 : (1 : ℝ) ≤ (L r : ℝ) := by exact_mod_cast hL1
      have hq_pow : q ^ r = ((1 + η) ^ r) ^ (-c_exp) := by
        dsimp only [q]
        rw [← Real.rpow_natCast ((1 + η) ^ (-c_exp)) r, ← Real.rpow_mul (by positivity),
          mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
      -- Bound E_up r
      have hup_m : rademacherMeasure (E_up r) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ (-c_exp)) * q ^ r) := by
        have heq_set : E_up r = {ω : ℕ → Bool |
            (1 + ε / 4) * Real.sqrt (((seq r + 1 : ℕ) : ℝ) * Real.log ((seq r + 1 : ℕ) : ℝ)) <
              supModFin (seq r + 1) (fun k : Fin (seq r + 1) => ω (0 + k.val))} := by
          ext ω; simp [E_up, maxModulus_eq_supModFin]
        rw [heq_set, rademacherMeasure_shift_cylinder 0 (seq r + 1) (fun s =>
          (1 + ε / 4) * Real.sqrt (((seq r + 1 : ℕ) : ℝ) * Real.log ((seq r + 1 : ℕ) : ℝ)) <
            supModFin (seq r + 1) s)]
        apply ENNReal.ofReal_le_ofReal
        have h1 := hN_up (seq r + 1) ((le_max_left _ _).trans hN_up_lo)
        have h2 : (((seq r + 1 : ℕ) : ℝ)) ^ (-(ε / 4 / 4)) ≤
            (((seq r + 1 : ℕ) : ℝ)) ^ (-c_exp) := by
          apply Real.rpow_le_rpow_of_exponent_le hseq1_ge1
          dsimp only [c_exp]
          have hsq : ε ^ 2 ≤ ε := by
            rw [sq]; exact mul_le_of_le_one_left hε0.le (by linarith only [hε1])
          linarith only [hsq, hε0]
        have h3 : (((seq r + 1 : ℕ) : ℝ)) ^ (-c_exp) ≤
            ((1 / 2) * (1 + η) ^ r) ^ (-c_exp) := by
          apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
          push_cast; linarith
        have h4 : ((1 / 2) * (1 + η) ^ r) ^ (-c_exp) = (1 / 2 : ℝ) ^ (-c_exp) * q ^ r := by
          rw [Real.mul_rpow (by positivity) (by positivity), hq_pow]
        exact h1.trans (h2.trans (h3.trans h4.le))
      -- Bound E_lo r
      have hlo_m : rademacherMeasure (E_lo r) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ (-c_exp)) * q ^ r) := by
        have heq_set : E_lo r = {ω : ℕ → Bool |
            supModFin (seq r + 1) (fun k : Fin (seq r + 1) => ω (0 + k.val)) <
              (1 - 2 * (ε / 8)) * Real.sqrt (((seq r + 1 : ℕ) : ℝ) * Real.log ((seq r + 1 : ℕ) : ℝ))} := by
          ext ω; simp [E_lo, maxModulus_eq_supModFin]
        rw [heq_set, rademacherMeasure_shift_cylinder 0 (seq r + 1) (fun s =>
          supModFin (seq r + 1) s <
            (1 - 2 * (ε / 8)) * Real.sqrt (((seq r + 1 : ℕ) : ℝ) * Real.log ((seq r + 1 : ℕ) : ℝ)))]
        apply ENNReal.ofReal_le_ofReal
        have h1 := hN_lo (seq r + 1) ((le_max_right _ _).trans hN_up_lo)
        have hexp_eq : -((ε / 8) ^ 2 / 8) = -c_exp := by dsimp only [c_exp]; ring
        rw [hexp_eq] at h1
        have h3 : (((seq r + 1 : ℕ) : ℝ)) ^ (-c_exp) ≤
            ((1 / 2) * (1 + η) ^ r) ^ (-c_exp) := by
          apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
          push_cast; linarith
        have h4 : ((1 / 2) * (1 + η) ^ r) ^ (-c_exp) = (1 / 2 : ℝ) ^ (-c_exp) * q ^ r := by
          rw [Real.mul_rpow (by positivity) (by positivity), hq_pow]
        exact h1.trans (h3.trans h4.le)
      -- Bound E_fl r
      have hfl_m : rademacherMeasure (E_fl r) ≤ ENNReal.ofReal ((2 * (η / 2) ^ (-c_exp)) * q ^ r) := by
        have h1 := rademacherMeasure_block_fluctuation_le (seq r + 1) (L r)
          (2 * Real.sqrt ((L r : ℝ) * Real.log (L r : ℝ)))
        have h2 := hN_fl (L r) hN_fl_le
        have h11 : (1 + (1 : ℝ)) = 2 := by norm_num
        rw [h11] at h2
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        have h3 : (L r : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (L r : ℝ) ^ (-c_exp) := by
          apply Real.rpow_le_rpow_of_exponent_le hL_ge1
          dsimp only [c_exp]
          have hsq : ε ^ 2 ≤ 1 := by
            have := sq_le_sq' (by linarith only [hε0]) (by linarith only [hε1] : ε ≤ 1)
            simpa using this
          linarith only [hsq]
        have h4 : (L r : ℝ) ^ (-c_exp) ≤ ((η / 2) * (1 + η) ^ r) ^ (-c_exp) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hL_ge (by linarith)
        have h5 : ((η / 2) * (1 + η) ^ r) ^ (-c_exp) = (η / 2) ^ (-c_exp) * q ^ r := by
          rw [Real.mul_rpow (by positivity) (by positivity), hq_pow]
        have hmul : 2 * prob_fin (L r) (fun ε_s => 2 * Real.sqrt ((L r : ℝ) * Real.log (L r : ℝ)) < supModFin (L r) ε_s) ≤
            2 * ((η / 2) ^ (-c_exp) * q ^ r) := by
          have := h2.trans (h3.trans (h4.trans h5.le))
          linarith
        linarith
      calc rademacherMeasure (E_up r ∪ E_lo r ∪ E_fl r)
          ≤ rademacherMeasure (E_up r ∪ E_lo r) + rademacherMeasure (E_fl r) := measure_union_le _ _
        _ ≤ rademacherMeasure (E_up r) + rademacherMeasure (E_lo r) + rademacherMeasure (E_fl r) := by
            gcongr; exact measure_union_le _ _
        _ ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ (-c_exp)) * q ^ r) +
              ENNReal.ofReal (((1 / 2 : ℝ) ^ (-c_exp)) * q ^ r) +
              ENNReal.ofReal ((2 * (η / 2) ^ (-c_exp)) * q ^ r) := by gcongr
        _ = ENNReal.ofReal (C_tot * q ^ r) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; dsimp only [C_tot]; ring
  have htsum_ne_top : (∑' r : ℕ, rademacherMeasure (Bad r)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (tsum_ofReal_geometric_ne_top hC_nn hq0 hq1) ?_
    exact ENNReal.tsum_le_tsum hmeas_le
  -- First Borel–Cantelli!
  have hbc : rademacherMeasure (limsup Bad atTop) = 0 :=
    measure_limsup_atTop_eq_zero htsum_ne_top
  have hae : ∀ᵐ ω ∂rademacherMeasure, ω ∉ limsup Bad atTop := by
    rw [ae_iff]
    simpa using hbc
  filter_upwards [hae] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    not_forall, not_exists] at hω
  obtain ⟨R₁, hR₁⟩ := hω
  set R₂ : ℕ := max R₀ R₁
  rw [Filter.eventually_atTop]
  refine ⟨seq R₂, fun n hn => ?_⟩
  have hseq_unbdd : ∃ r : ℕ, n < seq (r + 1) := by
    obtain ⟨r, hr⟩ := (htend_pow.eventually_gt_atTop ((n : ℝ) + 2)).exists
    refine ⟨r, ?_⟩
    have h1 : (1 + η) ^ (r + 1) - 1 < (seq (r + 1) : ℝ) := by
      have := Nat.lt_floor_add_one ((1 + η) ^ (r + 1))
      linarith
    have h2 : (1 + η) ^ r ≤ (1 + η) ^ (r + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + η) r]
    have hreal : (n : ℝ) < (seq (r + 1) : ℝ) := by linarith
    exact_mod_cast hreal
  have hex_ge : ∃ k : ℕ, n < seq (R₂ + k + 1) := by
    obtain ⟨r, hr⟩ := hseq_unbdd
    refine ⟨r, ?_⟩
    have hmono : seq (r + 1) ≤ seq (R₂ + r + 1) := by
      apply Nat.floor_mono
      exact pow_le_pow_right₀ h1η.le (by omega)
    exact lt_of_lt_of_le hr hmono
  let k0 : ℕ := Nat.find hex_ge
  let r : ℕ := R₂ + k0
  have hr_ge_R₀ : R₀ ≤ r := le_trans (le_max_left R₀ R₁) (Nat.le_add_right R₂ k0)
  have hr_ge_R₁ : R₁ ≤ r := le_trans (le_max_right R₀ R₁) (Nat.le_add_right R₂ k0)
  have hn_lt_succ : n < seq (r + 1) := Nat.find_spec hex_ge
  have hseq_le_n : seq r ≤ n := by
    by_cases hk0 : k0 = 0
    · simpa [r, hk0] using hn
    · have hprev := Nat.find_min hex_ge (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos)
      push Not at hprev
      have hidx : R₂ + (k0 - 1) + 1 = r := by dsimp only [r]; omega
      rwa [hidx] at hprev
  have hnotBad : ω ∉ Bad r := hR₁ r hr_ge_R₁
  have hnot_lt : ¬ r < R₀ := not_lt.mpr hr_ge_R₀
  simp only [Bad, hnot_lt, ↓reduceIte, Set.mem_union, not_or] at hnotBad
  obtain ⟨⟨hgood_up, hgood_lo⟩, hgood_fl⟩ := hnotBad
  simp only [E_up, E_lo, E_fl, Set.mem_setOf_eq, not_lt, not_exists] at hgood_up hgood_lo hgood_fl
  obtain ⟨hseq_half, hseq_le, _, hL_le, _, _, hseq_lt, hseq1_ratio, h10, hL1, hlog_ratio⟩ :=
    hseq_props r hr_ge_R₀
  have hn_lt_mL : n < seq r + L r := by dsimp only [L]; omega
  have hlog_n_le : Real.log (n : ℝ) ≤ (1 + η) * Real.log (seq r : ℝ) := by
    have hn_le_seq1 : (n : ℝ) ≤ (seq (r + 1) : ℝ) := by exact_mod_cast hn_lt_succ.le
    have h1 : (n : ℝ) ≤ (1 + 2 * η) * (1 + η) ^ r :=
      hn_le_seq1.trans (hseq1_ratio.trans (mul_le_mul_of_nonneg_left hseq_le (by positivity)))
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < 10) (le_trans h10 hseq_le_n))
    have h2 : Real.log (n : ℝ) ≤ Real.log ((1 + 2 * η) * (1 + η) ^ r) := Real.log_le_log hn_pos h1
    have h3 : Real.log ((1 / 2) * (1 + η) ^ r) ≤ Real.log (seq r : ℝ) :=
      Real.log_le_log (by positivity) hseq_half
    have h3' := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 + η)
    linarith only [h2, hlog_ratio, h3']
  have hlog_m1_le : Real.log ((seq r + 1 : ℕ) : ℝ) ≤ (1 + η) * Real.log (seq r : ℝ) := by
    have h1 : ((seq r + 1 : ℕ) : ℝ) ≤ (1 + 2 * η) * (1 + η) ^ r :=
      ((by exact_mod_cast hseq_lt : ((seq r + 1 : ℕ) : ℝ) ≤ (seq (r + 1) : ℝ)).trans hseq1_ratio).trans
        (mul_le_mul_of_nonneg_left hseq_le (by positivity))
    have h2 : Real.log ((seq r + 1 : ℕ) : ℝ) ≤ Real.log ((1 + 2 * η) * (1 + η) ^ r) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log ((1 / 2) * (1 + η) ^ r) ≤ Real.log (seq r : ℝ) :=
      Real.log_le_log (by positivity) hseq_half
    have h3' := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 + η)
    linarith only [h2, hlog_ratio, h3']
  exact ratio_bound_of_good_block hε0 hε1 rfl h10 hL1 hseq_le_n hn_lt_mL hL_le
    hlog_n_le hlog_m1_le ω hgood_up hgood_lo hgood_fl

/-- **Halász's Theorem (1973) / Salem–Zygmund (1954), Almost-Sure Sharp Law**:
for i.i.d. uniform Rademacher coefficients `ε_k ∈ {-1, +1}`, almost surely
`max_{|z|=1} |∑_{k=0}^n ε_k z^k| / √(n log n) → 1` as `n → ∞`. -/
theorem halasz_almost_surely :
    ∀ᵐ ω ∂rademacherMeasure,
      Tendsto (fun n : ℕ => maxModulus n ω / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
        atTop (nhds 1) := by
  have hall : ∀ m : ℕ, ∀ᵐ ω ∂rademacherMeasure, ∀ᶠ n : ℕ in atTop,
      |maxModulus n ω / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1| ≤
        1 / (4 * ((m : ℝ) + 1)) := fun m =>
    ae_eventually_abs_ratio_sub_one_le (by positivity) (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith)
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (4 * ε))
  have hm_lt : 1 / (4 * ((m : ℝ) + 1)) < ε := by
    have h1 : 1 / (4 * ε) < (m : ℝ) + 1 := lt_trans hm (by linarith)
    have h2 : 1 < ((m : ℝ) + 1) * (4 * ε) := (div_lt_iff₀ (by positivity : 0 < 4 * ε)).mp h1
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hev := hω m
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (hN n hn).trans_lt hm_lt

/-- **Erdős Problem #523 (Affirmative Resolution with `C = 1`)**:
There exists a constant `C > 0` such that, almost surely for i.i.d. uniform
`ε_k ∈ {-1, +1}`, `max_{|z|=1} |∑_{k=0}^n ε_k z^k| = (C + o(1)) √(n log n)`. -/
theorem erdos_523 :
    ∃ C : ℝ, 0 < C ∧
      ∀ᵐ ω ∂rademacherMeasure,
        Tendsto (fun n : ℕ => maxModulus n ω / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
          atTop (nhds C) :=
  ⟨1, zero_lt_one, halasz_almost_surely⟩

/-- **Salem–Zygmund (1954) / Halász (1973), Convergence in Probability**:
for every `ε > 0`, the probability on the finite uniform space `Signs (n + 1)` that
`|sup_{|z|=1} |∑_{k=0}^n ε_k z^k| / √((n + 1) log (n + 1)) - 1| > ε` tends to `0`. -/
theorem halasz_in_probability {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      prob_fin (n + 1) (fun s =>
        ε < |supModFin (n + 1) s / Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) - 1|))
      atTop (nhds 0) := by
  set δ : ℝ := min (ε / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ14 : δ ≤ 1 / 4 := min_le_right _ _
  have hδ1 : δ ≤ 1 := hδ14.trans (by norm_num)
  have h2δ_le : 2 * δ ≤ ε := by have := min_le_left (ε / 2) (1 / 4); linarith
  obtain ⟨N_up, hN_up⟩ := upper_bound_prob hδ0 hδ1
  obtain ⟨N_lo, hN_lo⟩ := lower_bound_prob hδ0 hδ14
  have hlim_up : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(δ / 4))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < δ / 4)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim_lo : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(δ ^ 2 / 8))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < δ ^ 2 / 8)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim_sum : Tendsto (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) ^ (-(δ / 4)) + ((n + 1 : ℕ) : ℝ) ^ (-(δ ^ 2 / 8))) atTop (nhds 0) := by
    simpa using hlim_up.add hlim_lo
  refine squeeze_zero' (Eventually.of_forall fun n => prob_fin_nonneg _ _) ?_ hlim_sum
  filter_upwards [eventually_ge_atTop (max (max N_up N_lo) 3)] with n hn
  have hn_up : N_up ≤ n + 1 := by omega
  have hn_lo : N_lo ≤ n + 1 := by omega
  have hn3 : 3 ≤ n + 1 := by omega
  set S : ℝ := Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
  have hS_pos : 0 < S := by
    have h1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
    have hlog : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos h1
    positivity
  have hsub : prob_fin (n + 1) (fun s => ε < |supModFin (n + 1) s / S - 1|) ≤
      prob_fin (n + 1) (fun s => (1 + δ) * S < supModFin (n + 1) s) +
      prob_fin (n + 1) (fun s => supModFin (n + 1) s < (1 - 2 * δ) * S) := by
    have himp : ∀ s : Signs (n + 1), ε < |supModFin (n + 1) s / S - 1| →
        ∃ b : Bool, if b then (1 + δ) * S < supModFin (n + 1) s
          else supModFin (n + 1) s < (1 - 2 * δ) * S := by
      intro s hs
      rw [lt_abs] at hs
      rcases hs with hgt | hlt
      · refine ⟨true, ?_⟩
        simp only [↓reduceIte]
        have : 1 + δ < supModFin (n + 1) s / S := by linarith
        exact (lt_div_iff₀ hS_pos).mp this
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have : supModFin (n + 1) s / S < 1 - 2 * δ := by linarith
        exact (div_lt_iff₀ hS_pos).mp this
    have hun := (prob_fin_mono himp).trans (prob_fin_exists_le _)
    simpa [Fintype.sum_bool] using hun
  exact hsub.trans (add_le_add (hN_up (n + 1) hn_up) (hN_lo (n + 1) hn_lo))

end Erdos523
