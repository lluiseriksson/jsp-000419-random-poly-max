import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators
open Real Complex Finset

namespace RandomPoly

/-!
# Elementary Inequalities, Dirichlet Sums, and Bernstein-Type Grid Discretization

All analytical estimates needed for the sharp upper and lower bounds in
Erdős Problem #523 (Salem–Zygmund 1954 / Halász 1973), proved cleanly from
elementary calculus, telescoping trigonometric identities, and the maximum
modulus / Cauchy derivative principles.
-/

section HyperbolicAndExp

/-- For all `v ≥ 0`, `0 ≤ sinh v`. -/
lemma sinh_nonneg_of_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ Real.sinh v := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-v) ≤ Real.exp v := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- For all `v : ℝ`, `1 ≤ cosh v`. -/
lemma one_le_cosh_val (v : ℝ) : 1 ≤ Real.cosh v := by
  rw [Real.cosh_eq]
  have hsq : 0 ≤ (Real.exp (v / 2) - Real.exp (-(v / 2))) ^ 2 := sq_nonneg _
  have h1 : Real.exp (v / 2) ^ 2 = Real.exp v := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(v / 2)) ^ 2 = Real.exp (-v) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (v / 2) * Real.exp (-(v / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

/-- For all `v ≥ 0`, `sinh v ≤ v * cosh v`. -/
lemma sinh_le_mul_cosh {v : ℝ} (hv : 0 ≤ v) : Real.sinh v ≤ v * Real.cosh v := by
  let h : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (x * Real.sinh x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t * Real.cosh t) (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id x).fun_mul (Real.hasDerivAt_cosh x)
    exact (h1.fun_sub (Real.hasDerivAt_sinh x)).congr_deriv (by ring)
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous (fun x => (hh_deriv x).differentiableAt)).continuousOn
    · exact fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hh_deriv x).deriv]
      exact mul_nonneg (Set.mem_Ioi.mp hx).le (sinh_nonneg_of_nonneg (Set.mem_Ioi.mp hx).le)
  have h0 : h 0 ≤ h v := hmono Set.self_mem_Ici hv hv
  simp only [h, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

/-- Gaussian upper bound on `cosh`: for all `v : ℝ`, `cosh v ≤ exp (v^2 / 2)`. -/
lemma cosh_le_exp_half_sq (v : ℝ) : Real.cosh v ≤ Real.exp (v ^ 2 / 2) := by
  suffices h : ∀ u : ℝ, 0 ≤ u → Real.cosh u ≤ Real.exp (u ^ 2 / 2) by
    rcases le_total 0 v with hv | hv
    · exact h v hv
    · have := h (-v) (neg_nonneg.mpr hv)
      simpa [Real.cosh_neg] using this
  intro u hu
  let g : ℝ → ℝ := fun x => Real.cosh x * Real.exp (-(x ^ 2 / 2))
  have hg_deriv : ∀ x : ℝ, HasDerivAt g ((Real.sinh x - x * Real.cosh x) * Real.exp (-(x ^ 2 / 2))) x := by
    intro x
    have h1 := Real.hasDerivAt_cosh x
    have h2 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x :=
      (((hasDerivAt_pow 2 x).div_const 2).fun_neg).congr_deriv (by ring)
    exact (h1.fun_mul h2.exp).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (Differentiable.continuous (fun x => (hg_deriv x).differentiableAt)).continuousOn
    · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hg_deriv x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (sinh_le_mul_cosh (Set.mem_Ioi.mp hx).le))
        (Real.exp_pos _).le
  have h0 : g u ≤ g 0 := hanti Set.self_mem_Ici hu hu
  simp only [g, Real.cosh_zero, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h0
  calc Real.cosh u = Real.cosh u * Real.exp (-(u ^ 2 / 2)) * Real.exp (u ^ 2 / 2) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (u ^ 2 / 2) := mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
    _ = Real.exp (u ^ 2 / 2) := one_mul _

/-- For all `v ≥ 0`, `sinh v ≤ v * exp (v^2 / 2)`. -/
lemma sinh_le_mul_exp_half_sq {v : ℝ} (hv : 0 ≤ v) :
    Real.sinh v ≤ v * Real.exp (v ^ 2 / 2) := by
  let q : ℝ → ℝ := fun x => Real.sinh x * Real.exp (-(x ^ 2 / 2)) - x
  have hq_deriv : ∀ x : ℝ, HasDerivAt q
      ((Real.cosh x - x * Real.sinh x) * Real.exp (-(x ^ 2 / 2)) - 1) x := by
    intro x
    have h1 := Real.hasDerivAt_sinh x
    have h2 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x :=
      (((hasDerivAt_pow 2 x).div_const 2).fun_neg).congr_deriv (by ring)
    exact ((h1.fun_mul h2.exp).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hanti : AntitoneOn q (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (Differentiable.continuous (fun x => (hq_deriv x).differentiableAt)).continuousOn
    · exact fun x _ => (hq_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hq_deriv x).deriv]
      have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      have h1 : Real.cosh x - x * Real.sinh x ≤ Real.cosh x :=
        sub_le_self _ (mul_nonneg hx0 (sinh_nonneg_of_nonneg hx0))
      have h2 : Real.cosh x * Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
        calc Real.cosh x * Real.exp (-(x ^ 2 / 2))
            ≤ Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right (cosh_le_exp_half_sq x) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : (Real.cosh x - x * Real.sinh x) * Real.exp (-(x ^ 2 / 2)) ≤ 1 :=
        (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h2
      linarith
  have h0 : q v ≤ q 0 := hanti Set.self_mem_Ici hv hv
  simp only [q, Real.sinh_zero, zero_mul, sub_self] at h0
  have hle : Real.sinh v * Real.exp (-(v ^ 2 / 2)) ≤ v := by linarith
  calc Real.sinh v = Real.sinh v * Real.exp (-(v ^ 2 / 2)) * Real.exp (v ^ 2 / 2) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ v * Real.exp (v ^ 2 / 2) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- For all `v ≥ 0`, `v ≤ sinh v`. -/
lemma le_sinh {v : ℝ} (hv : 0 ≤ v) : v ≤ Real.sinh v := by
  let r : ℝ → ℝ := fun x => Real.sinh x - x
  have hr_deriv : ∀ x : ℝ, HasDerivAt r (Real.cosh x - 1) x := fun x =>
    (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
  have hmono : MonotoneOn r (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous (fun x => (hr_deriv x).differentiableAt)).continuousOn
    · exact fun x _ => (hr_deriv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hr_deriv x).deriv]
      linarith [one_le_cosh_val x]
  have h0 : r 0 ≤ r v := hmono Set.self_mem_Ici hv hv
  simp only [r, Real.sinh_zero, sub_self] at h0
  linarith

/-- Upper tilted hyperbolic bound: for `u ≥ 0` and `v ≥ 0`,
`cosh v + u * sinh v ≤ exp (v^2 / 2 + u * v)`. -/
lemma cosh_add_mul_sinh_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.cosh v + u * Real.sinh v ≤ Real.exp (v ^ 2 / 2 + u * v) := by
  have h1 : Real.cosh v + u * Real.sinh v ≤ Real.exp (v ^ 2 / 2) * (1 + u * v) := by
    have hc := cosh_le_exp_half_sq v
    have hs := mul_le_mul_of_nonneg_left (sinh_le_mul_exp_half_sq hv) hu
    linarith
  have h2 : 1 + u * v ≤ Real.exp (u * v) := by
    linarith [Real.add_one_le_exp (u * v)]
  calc Real.cosh v + u * Real.sinh v
      ≤ Real.exp (v ^ 2 / 2) * (1 + u * v) := h1
    _ ≤ Real.exp (v ^ 2 / 2) * Real.exp (u * v) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp (v ^ 2 / 2 + u * v) := (Real.exp_add _ _).symm

/-- Lower tilted hyperbolic bound: for `u ≥ 0` and `v ≥ 0`,
`cosh v - u * sinh v ≤ exp (v^2 / 2 - u * v + u * v^3 / 2)`. -/
lemma cosh_sub_mul_sinh_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.cosh v - u * Real.sinh v ≤ Real.exp (v ^ 2 / 2 - u * v + u * v ^ 3 / 2) := by
  have h1 : Real.cosh v - u * Real.sinh v ≤
      Real.exp (v ^ 2 / 2) * (1 - u * v * Real.exp (-(v ^ 2 / 2))) := by
    have hc := cosh_le_exp_half_sq v
    have hs := mul_le_mul_of_nonneg_left (le_sinh hv) hu
    have hmul : Real.exp (v ^ 2 / 2) * (1 - u * v * Real.exp (-(v ^ 2 / 2))) =
        Real.exp (v ^ 2 / 2) - u * v := by
      rw [mul_sub, mul_one]
      have : Real.exp (v ^ 2 / 2) * (u * v * Real.exp (-(v ^ 2 / 2))) =
          u * v * (Real.exp (v ^ 2 / 2) * Real.exp (-(v ^ 2 / 2))) := by ring
      rw [this, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have h2 : 1 - u * v * Real.exp (-(v ^ 2 / 2)) ≤ Real.exp (-(u * v * Real.exp (-(v ^ 2 / 2)))) := by
    linarith [Real.add_one_le_exp (-(u * v * Real.exp (-(v ^ 2 / 2))))]
  have h3 : 1 - v ^ 2 / 2 ≤ Real.exp (-(v ^ 2 / 2)) := by
    linarith [Real.add_one_le_exp (-(v ^ 2 / 2))]
  have h4 : -(u * v * Real.exp (-(v ^ 2 / 2))) ≤ -u * v + u * v ^ 3 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left h3 (mul_nonneg hu hv)
    nlinarith
  calc Real.cosh v - u * Real.sinh v
      ≤ Real.exp (v ^ 2 / 2) * (1 - u * v * Real.exp (-(v ^ 2 / 2))) := h1
    _ ≤ Real.exp (v ^ 2 / 2) * Real.exp (-(u * v * Real.exp (-(v ^ 2 / 2)))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp (v ^ 2 / 2 + -(u * v * Real.exp (-(v ^ 2 / 2)))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (v ^ 2 / 2 - u * v + u * v ^ 3 / 2) := by
        apply Real.exp_le_exp.mpr
        linarith

/-- Symmetric cubic exponential upper bound: for `|x| ≤ 1 / 2`,
`1 + x ≤ exp (x - x^2 / 2 + |x|^3)`. -/
lemma one_add_le_exp_cubic {x : ℝ} (hx : |x| ≤ 1 / 2) :
    1 + x ≤ Real.exp (x - x ^ 2 / 2 + |x| ^ 3) := by
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    let f : ℝ → ℝ := fun t => (1 + t) * Real.exp (-t + t ^ 2 / 2 - t ^ 3)
    have hf_deriv : ∀ t : ℝ, HasDerivAt f
        ((-2 * t ^ 2 - 3 * t ^ 3) * Real.exp (-t + t ^ 2 / 2 - t ^ 3)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ => -s + s ^ 2 / 2 - s ^ 3) (-1 + t - 3 * t ^ 2) t := by
        have ha : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).fun_neg
        have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t ^ (2 - 1) / 2) t :=
          (hasDerivAt_pow 2 t).div_const 2
        have hc : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ (3 - 1)) t := hasDerivAt_pow 3 t
        exact ((ha.fun_add hb).fun_sub hc).congr_deriv (by ring)
      exact (h1.fun_mul h2.exp).congr_deriv (by ring)
    have hanti : AntitoneOn f (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact (Differentiable.continuous (fun t => (hf_deriv t).differentiableAt)).continuousOn
      · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hf_deriv t).deriv]
        have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
        have hneg : -2 * t ^ 2 - 3 * t ^ 3 ≤ 0 := by nlinarith [ht0, sq_nonneg t]
        exact mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le
    have h0 : f x ≤ f 0 := hanti Set.self_mem_Ici hx0 hx0
    simp only [f, add_zero, neg_zero, zero_pow two_ne_zero, zero_pow (by norm_num : 3 ≠ 0),
      zero_div, sub_zero, Real.exp_zero, mul_one] at h0
    calc 1 + x = (1 + x) * Real.exp (-x + x ^ 2 / 2 - x ^ 3) * Real.exp (x - x ^ 2 / 2 + x ^ 3) := by
          rw [mul_assoc, ← Real.exp_add]
          have : -x + x ^ 2 / 2 - x ^ 3 + (x - x ^ 2 / 2 + x ^ 3) = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp (x - x ^ 2 / 2 + x ^ 3) := mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
      _ = Real.exp (x - x ^ 2 / 2 + x ^ 3) := one_mul _
  · set y : ℝ := -x
    have hy0 : 0 ≤ y := neg_nonneg.mpr hx0
    have hy12 : y ≤ 1 / 2 := by
      have : |x| = y := abs_of_nonpos hx0
      linarith
    have hx_eq : x = -y := by ring
    rw [abs_of_nonpos hx0, show -x = y from rfl, hx_eq]
    let g : ℝ → ℝ := fun t => (1 - t) * Real.exp (t + t ^ 2 / 2 - t ^ 3)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g
        (t ^ 2 * (3 * t - 4) * Real.exp (t + t ^ 2 / 2 - t ^ 3)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ => s + s ^ 2 / 2 - s ^ 3) (1 + t - 3 * t ^ 2) t := by
        have ha : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
        have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t ^ (2 - 1) / 2) t :=
          (hasDerivAt_pow 2 t).div_const 2
        have hc : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ (3 - 1)) t := hasDerivAt_pow 3 t
        exact ((ha.fun_add hb).fun_sub hc).congr_deriv (by ring)
      exact (h1.fun_mul h2.exp).congr_deriv (by ring)
    have hanti : AntitoneOn g (Set.Icc 0 (1 / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
      · exact (Differentiable.continuous (fun t => (hg_deriv t).differentiableAt)).continuousOn
      · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t).deriv]
        have hneg : t ^ 2 * (3 * t - 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith [ht.2])
        exact mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le
    have h0 : g y ≤ g 0 := hanti ⟨le_refl 0, by norm_num⟩ ⟨hy0, hy12⟩ hy0
    simp only [g, sub_zero, zero_pow two_ne_zero, zero_pow (by norm_num : 3 ≠ 0),
      zero_div, add_zero, Real.exp_zero, mul_one] at h0
    have hrew : -y - (-y) ^ 2 / 2 + y ^ 3 = -(y + y ^ 2 / 2 - y ^ 3) := by ring
    rw [hrew]
    calc 1 + -y = (1 - y) * Real.exp (y + y ^ 2 / 2 - y ^ 3) * Real.exp (-(y + y ^ 2 / 2 - y ^ 3)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; ring
      _ ≤ 1 * Real.exp (-(y + y ^ 2 / 2 - y ^ 3)) := mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
      _ = Real.exp (-(y + y ^ 2 / 2 - y ^ 3)) := one_mul _

end HyperbolicAndExp

section DirichletSums

/-- Telescoping bound on a shifted cosine sum:
`|∑_{k=0}^{n-1} cos(k θ + α)| ≤ 1 / |sin(θ / 2)|` whenever `sin(θ / 2) ≠ 0`. -/
lemma abs_sum_cos_le (n : ℕ) (θ α : ℝ) (hsin : Real.sin (θ / 2) ≠ 0) :
    |∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * θ + α)| ≤ 1 / |Real.sin (θ / 2)| := by
  have h2sin_pos : 0 < 2 * |Real.sin (θ / 2)| := by
    positivity
  have htele : 2 * Real.sin (θ / 2) * (∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * θ + α)) =
      Real.sin ((n : ℝ) * θ - θ / 2 + α) - Real.sin (-(θ / 2) + α) := by
    rw [Finset.mul_sum]
    have hterm : ∀ k : ℕ, 2 * Real.sin (θ / 2) * Real.cos ((k : ℝ) * θ + α) =
        Real.sin (((k + 1 : ℕ) : ℝ) * θ - θ / 2 + α) - Real.sin ((k : ℝ) * θ - θ / 2 + α) := by
      intro k
      have h1 : (((k + 1 : ℕ) : ℝ) * θ - θ / 2 + α) = ((k : ℝ) * θ + α) + θ / 2 := by
        push_cast; ring
      have h2 : ((k : ℝ) * θ - θ / 2 + α) = ((k : ℝ) * θ + α) - θ / 2 := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun k : ℕ => Real.sin ((k : ℝ) * θ - θ / 2 + α)) n]
    simp
  have habs : 2 * |Real.sin (θ / 2)| * |∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * θ + α)| ≤ 2 := by
    have hmul : |2 * Real.sin (θ / 2) * (∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * θ + α))| =
        2 * |Real.sin (θ / 2)| * |∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * θ + α)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← hmul, htele]
    calc |Real.sin ((n : ℝ) * θ - θ / 2 + α) - Real.sin (-(θ / 2) + α)|
        ≤ |Real.sin ((n : ℝ) * θ - θ / 2 + α)| + |Real.sin (-(θ / 2) + α)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  rw [le_div_iff₀ (abs_pos.mpr hsin)]
  linarith

/-- Variance identity for cosine-squared sums:
`|∑_{k=0}^{n-1} cos^2(k θ - φ) - n / 2| ≤ 1 / (2 * |sin θ|)` whenever `sin θ ≠ 0`. -/
lemma abs_sum_cos_sq_sub_half_le (n : ℕ) (θ φ : ℝ) (hsin : Real.sin θ ≠ 0) :
    |∑ k ∈ Finset.range n, (Real.cos ((k : ℝ) * θ - φ)) ^ 2 - (n : ℝ) / 2| ≤
      1 / (2 * |Real.sin θ|) := by
  have hcos_sq : ∀ k : ℕ, (Real.cos ((k : ℝ) * θ - φ)) ^ 2 =
      1 / 2 + (1 / 2) * Real.cos ((k : ℝ) * (2 * θ) + (-2 * φ)) := by
    intro k
    have h := Real.cos_two_mul ((k : ℝ) * θ - φ)
    have harg : 2 * ((k : ℝ) * θ - φ) = (k : ℝ) * (2 * θ) + (-2 * φ) := by ring
    rw [harg] at h
    linarith
  have hsum : ∑ k ∈ Finset.range n, (Real.cos ((k : ℝ) * θ - φ)) ^ 2 - (n : ℝ) / 2 =
      (1 / 2) * ∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * (2 * θ) + (-2 * φ)) := by
    simp_rw [hcos_sq]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [hsum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsin' : Real.sin ((2 * θ) / 2) ≠ 0 := by simpa using hsin
  have hbound := abs_sum_cos_le n (2 * θ) (-2 * φ) hsin'
  simp only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hbound
  calc (1 / 2) * |∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * (2 * θ) + (-2 * φ))|
      ≤ (1 / 2) * (1 / |Real.sin θ|) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = 1 / (2 * |Real.sin θ|) := by ring

end DirichletSums

section BernsteinGrid

/-- A polynomial of degree `< n` with complex coefficients `c`. -/
def trigPoly (n : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, c k * z ^ k

lemma differentiable_trigPoly (n : ℕ) (c : ℕ → ℂ) : Differentiable ℂ (trigPoly n c) := by
  unfold trigPoly
  refine Differentiable.fun_sum fun k _ => ?_
  exact (differentiable_const (c k)).mul (differentiable_id.pow k)

/-- Maximum modulus principle on the closed unit disk for `trigPoly`. -/
lemma norm_trigPoly_le_of_norm_le_one (n : ℕ) (c : ℕ → ℂ) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖trigPoly n c z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖trigPoly n c z‖ ≤ M := by
  have hU : Bornology.IsBounded (Metric.ball (0 : ℂ) 1) := Metric.isBounded_ball
  have hd : DiffContOnCl ℂ (trigPoly n c) (Metric.ball (0 : ℂ) 1) :=
    (differentiable_trigPoly n c).diffContOnCl
  have hfr : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖trigPoly n c w‖ ≤ M := by
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hw
    exact hM w hw
  have hcl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
    exact hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hU hd hfr hcl

/-- Growth bound outside the unit disk: for `‖w‖ ≥ 1`, `‖P(w)‖ ≤ ‖w‖^(n-1) * M`. -/
lemma norm_trigPoly_le_of_one_le_norm {n : ℕ} (_hn : 1 ≤ n) (c : ℕ → ℂ) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖trigPoly n c z‖ ≤ M) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖trigPoly n c w‖ ≤ ‖w‖ ^ (n - 1) * M := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    linarith
  let crev : ℕ → ℂ := fun k => c (n - 1 - k)
  have hrev_eq : ∀ z : ℂ, z ≠ 0 →
      trigPoly n crev z = z ^ (n - 1) * trigPoly n c z⁻¹ := by
    intro z hz
    unfold trigPoly
    rw [Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range n, crev k * z ^ k =
        ∑ k ∈ Finset.range n, crev (n - 1 - k) * z ^ (n - 1 - k) := by
      exact (Finset.sum_range_reflect (fun k => crev k * z ^ k) n).symm
    rw [hsum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    have hidx : n - 1 - (n - 1 - k) = k := Nat.sub_sub_self hkn
    simp only [crev, hidx]
    have hpow : z ^ (n - 1 - k) = z ^ (n - 1) * (z⁻¹) ^ k := by
      rw [inv_pow]
      have h1 : z ^ (n - 1) = z ^ (n - 1 - k) * z ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      rw [h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hz), mul_one]
    rw [hpow]
    ring
  have hMrev : ∀ u : ℂ, ‖u‖ = 1 → ‖trigPoly n crev u‖ ≤ M := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h; rw [h, norm_zero] at hu; norm_num at hu
    rw [hrev_eq u hu0, norm_mul, norm_pow, hu, one_pow, one_mul]
    exact hM u⁻¹ (by rw [norm_inv, hu, inv_one])
  have hw_inv_le : ‖w⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hw
  have hQ : ‖trigPoly n crev w⁻¹‖ ≤ M :=
    norm_trigPoly_le_of_norm_le_one n crev hMrev hw_inv_le
  have hPw : trigPoly n c w = w ^ (n - 1) * trigPoly n crev w⁻¹ := by
    rw [hrev_eq w⁻¹ (inv_ne_zero hw0), inv_inv, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero (n - 1) hw0), one_mul]
  rw [hPw, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left hQ (pow_nonneg (norm_nonneg w) (n - 1))

/-- On the disk `‖w‖ ≤ 1 + 1 / n`, `‖P(w)‖ ≤ e * M`. -/
lemma norm_trigPoly_le_exp_mul {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℂ) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖trigPoly n c z‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ 1 + 1 / (n : ℝ)) :
    ‖trigPoly n c w‖ ≤ Real.exp 1 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 norm_one)
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  rcases le_total ‖w‖ 1 with hle | hge
  · calc ‖trigPoly n c w‖ ≤ M := norm_trigPoly_le_of_norm_le_one n c hM hle
      _ = 1 * M := (one_mul M).symm
      _ ≤ Real.exp 1 * M := mul_le_mul_of_nonneg_right he1 hM0
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow : ‖w‖ ^ (n - 1) ≤ Real.exp 1 := by
      have h1 : ‖w‖ ^ (n - 1) ≤ (1 + 1 / (n : ℝ)) ^ (n - 1) :=
        pow_le_pow_left₀ (norm_nonneg w) hw (n - 1)
      have h2 : (1 + 1 / (n : ℝ)) ^ (n - 1) ≤ (1 + 1 / (n : ℝ)) ^ n :=
        pow_le_pow_right₀ (by linarith [one_div_pos.mpr hn_pos]) (Nat.sub_le n 1)
      have h3 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
        have hstep : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (n : ℝ))]
        calc (1 + 1 / (n : ℝ)) ^ n
            ≤ (Real.exp (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hstep n
          _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp 1 := by rw [mul_one_div_cancel hn_pos.ne']
      exact h1.trans (h2.trans h3)
    calc ‖trigPoly n c w‖ ≤ ‖w‖ ^ (n - 1) * M := norm_trigPoly_le_of_one_le_norm hn c hM hge
      _ ≤ Real.exp 1 * M := mul_le_mul_of_nonneg_right hpow hM0

/-- Bernstein-type derivative bound on the unit circle via Cauchy's inequality:
`‖P'(z₀)‖ ≤ e * n * M` for all `‖z₀‖ = 1`. -/
lemma norm_deriv_trigPoly_le {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℂ) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖trigPoly n c z‖ ≤ M)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) :
    ‖deriv (trigPoly n c) z₀‖ ≤ Real.exp 1 * (n : ℝ) * M := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have hd : DiffContOnCl ℂ (trigPoly n c) (Metric.ball z₀ (1 / (n : ℝ))) :=
    (differentiable_trigPoly n c).diffContOnCl
  have hC : ∀ z ∈ Metric.sphere z₀ (1 / (n : ℝ)), ‖trigPoly n c z‖ ≤ Real.exp 1 * M := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hzn : ‖z‖ ≤ 1 + 1 / (n : ℝ) := by
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ = 1 / (n : ℝ) + 1 := by rw [hz, hz₀]
        _ = 1 + 1 / (n : ℝ) := by ring
    exact norm_trigPoly_le_exp_mul hn c hM hzn
  have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd hC
  calc ‖deriv (trigPoly n c) z₀‖ ≤ (Real.exp 1 * M) / (1 / (n : ℝ)) := hbound
    _ = Real.exp 1 * (n : ℝ) * M := by field_simp

/-- Lipschitz bound on the unit circle:
`‖P(e^{i θ₁}) - P(e^{i θ₂})‖ ≤ e * n * M * |θ₁ - θ₂|`. -/
lemma norm_trigPoly_exp_sub_le {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℂ) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖trigPoly n c z‖ ≤ M) (θ₁ θ₂ : ℝ) :
    ‖trigPoly n c (Complex.exp (θ₁ * Complex.I)) -
      trigPoly n c (Complex.exp (θ₂ * Complex.I))‖ ≤
      Real.exp 1 * (n : ℝ) * M * |θ₁ - θ₂| := by
  let g : ℝ → ℂ := fun θ => trigPoly n c (Complex.exp ((θ : ℂ) * Complex.I))
  have hg_deriv : ∀ θ : ℝ, HasDerivAt g
      (deriv (trigPoly n c) (Complex.exp ((θ : ℂ) * Complex.I)) *
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) θ :=
      (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * (1 * Complex.I)) θ :=
      HasDerivAt.cexp h1
    have h3 : HasDerivAt (trigPoly n c)
        (deriv (trigPoly n c) (Complex.exp ((θ : ℂ) * Complex.I)))
        (Complex.exp ((θ : ℂ) * Complex.I)) :=
      (differentiable_trigPoly n c _).hasDerivAt
    have hcomp := (h3.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ h2
    exact hcomp.congr_deriv (by simp; ring)
  have hnorm_deriv : ∀ θ ∈ (Set.univ : Set ℝ),
      ‖deriv g θ‖ ≤ Real.exp 1 * (n : ℝ) * M := by
    intro θ _
    rw [(hg_deriv θ).deriv, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact norm_deriv_trigPoly_le hn c hM (Complex.norm_exp_ofReal_mul_I θ)
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun θ _ => (hg_deriv θ).differentiableAt) hnorm_deriv convex_univ
    (Set.mem_univ θ₂) (Set.mem_univ θ₁)
  simpa [g, Real.norm_eq_abs] using hlip

/-- Existence of a nearest uniform grid point modulo `2π`:
for any `Mgrid ≥ 1` and `θ : ℝ`, there exist `j : Fin Mgrid` and `m : ℤ` such that
`|θ - (2π j / Mgrid + 2π m)| ≤ π / Mgrid`. -/
lemma exists_nearest_grid_angle {Mgrid : ℕ} (hM : 1 ≤ Mgrid) (θ : ℝ) :
    ∃ (j : Fin Mgrid) (m : ℤ),
      |θ - (2 * Real.pi * (j : ℝ) / (Mgrid : ℝ) + 2 * Real.pi * (m : ℝ))| ≤
        Real.pi / (Mgrid : ℝ) := by
  have hMpos : (0 : ℝ) < Mgrid := Nat.cast_pos.mpr hM
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let x : ℝ := θ * (Mgrid : ℝ) / (2 * Real.pi)
  let r : ℤ := round x
  have hr : |x - (r : ℝ)| ≤ 1 / 2 := abs_sub_round x
  let j_int : ℤ := r % (Mgrid : ℤ)
  let m : ℤ := r / (Mgrid : ℤ)
  have hM_int_pos : (0 : ℤ) < (Mgrid : ℤ) := Int.natCast_pos.mpr hM
  have hj_nonneg : 0 ≤ j_int := Int.emod_nonneg r hM_int_pos.ne'
  have hj_lt : j_int < (Mgrid : ℤ) := Int.emod_lt_of_pos r hM_int_pos
  let j : Fin Mgrid := ⟨j_int.toNat, by omega⟩
  refine ⟨j, m, ?_⟩
  have hr_eq : (r : ℝ) = (j : ℝ) + (Mgrid : ℝ) * (m : ℝ) := by
    have hint : r = j_int + (Mgrid : ℤ) * m := by
      have := Int.mul_ediv_add_emod r (Mgrid : ℤ)
      linarith
    have hj_cast : (j : ℝ) = (j_int : ℝ) := by
      have h1 : (j.val : ℤ) = j_int := Int.toNat_of_nonneg hj_nonneg
      exact_mod_cast h1
    rw [hj_cast]
    exact_mod_cast hint
  have hdiff : θ - (2 * Real.pi * (j : ℝ) / (Mgrid : ℝ) + 2 * Real.pi * (m : ℝ)) =
      (2 * Real.pi / (Mgrid : ℝ)) * (x - (r : ℝ)) := by
    rw [hr_eq]
    dsimp only [x]
    field_simp
  rw [hdiff, abs_mul, abs_of_pos (div_pos h2pi hMpos)]
  calc (2 * Real.pi / (Mgrid : ℝ)) * |x - (r : ℝ)|
      ≤ (2 * Real.pi / (Mgrid : ℝ)) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hr (div_pos h2pi hMpos).le
    _ = Real.pi / (Mgrid : ℝ) := by ring

/-- Direction-net bound in `ℂ`: for any `K ≥ 3` and `w : ℂ`, there exists `l : Fin K` such that
`cos(π / K) * ‖w‖ ≤ Re(exp(-i * 2π l / K) * w)`. -/
lemma exists_direction_re_ge {K : ℕ} (hK : 3 ≤ K) (w : ℂ) :
    ∃ l : Fin K, Real.cos (Real.pi / (K : ℝ)) * ‖w‖ ≤
      (Complex.exp (-((2 * Real.pi * (l : ℝ) / (K : ℝ) : ℝ) * Complex.I)) * w).re := by
  have hK1 : 1 ≤ K := by omega
  obtain ⟨l, m, hlm⟩ := exists_nearest_grid_angle hK1 (Complex.arg w)
  refine ⟨l, ?_⟩
  set φ : ℝ := 2 * Real.pi * (l : ℝ) / (K : ℝ)
  have hw : w = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w).symm
  have hprod : (Complex.exp (-((φ : ℂ) * Complex.I)) * w).re =
      ‖w‖ * Real.cos (Complex.arg w - φ) := by
    conv_lhs => rw [hw]
    have hmul : Complex.exp (-((φ : ℂ) * Complex.I)) *
        ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) =
        (‖w‖ : ℂ) * Complex.exp (((Complex.arg w - φ : ℝ) : ℂ) * Complex.I) := by
      have : -((φ : ℂ) * Complex.I) + (Complex.arg w : ℂ) * Complex.I =
          ((Complex.arg w - φ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, this]
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [hprod]
  have hcos_eq : Real.cos (Complex.arg w - φ) =
      Real.cos (Complex.arg w - (φ + 2 * Real.pi * (m : ℝ))) := by
    have : Complex.arg w - φ =
        (Complex.arg w - (φ + 2 * Real.pi * (m : ℝ))) + (m : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  rw [hcos_eq]
  have hpiK_le : Real.pi / (K : ℝ) ≤ Real.pi := by
    have hKge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    exact div_le_self Real.pi_pos.le hKge1
  have hcos_ge : Real.cos (Real.pi / (K : ℝ)) ≤
      Real.cos (Complex.arg w - (φ + 2 * Real.pi * (m : ℝ))) := by
    rw [← Real.cos_abs (Complex.arg w - (φ + 2 * Real.pi * (m : ℝ)))]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hlm.trans hpiK_le⟩
      ⟨by positivity, hpiK_le⟩
      hlm
  nlinarith [norm_nonneg w]

/-- Compact attainment of the maximum modulus of `trigPoly` on the unit circle. -/
lemma exists_max_trigPoly_on_circle (n : ℕ) (c : ℕ → ℂ) :
    ∃ θ₀ : ℝ, ∀ θ : ℝ,
      ‖trigPoly n c (Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        ‖trigPoly n c (Complex.exp ((θ₀ : ℂ) * Complex.I))‖ := by
  let f : ℝ → ℝ := fun θ => ‖trigPoly n c (Complex.exp ((θ : ℂ) * Complex.I))‖
  have hf_cont : Continuous f := by
    refine Continuous.norm ?_
    exact (differentiable_trigPoly n c).continuous.comp
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_refl 0, by positivity⟩
  obtain ⟨θ₀, _, hθ₀⟩ := hcomp.exists_isMaxOn hne hf_cont.continuousOn
  refine ⟨θ₀, fun θ => ?_⟩
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have h2 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    constructor
    · dsimp only [θ']
      have := (le_div_iff₀ h2pi_pos).mp h1
      linarith
    · dsimp only [θ']
      have := (div_lt_iff₀ h2pi_pos).mp h2
      linarith
  have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ' : ℂ) * Complex.I) := by
    have : (θ : ℂ) * Complex.I = (θ' : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [θ']
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  change ‖trigPoly n c (Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ f θ₀
  rw [hexp_eq]
  exact hθ₀ hθ'_mem

/-- Complete finite grid-and-direction discretization of the maximum modulus on the unit circle:
if `Re(e^{-i φ_l} P(e^{i θ_j})) ≤ B` for all grid angles `θ_j` (`j : Fin Mgrid`) and
directions `φ_l` (`l : Fin K`), then
`(1 - e * n * π / Mgrid) * cos(π / K) * M ≤ B`. -/
lemma max_modulus_le_of_grid_re_le {n Mgrid K : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ Mgrid) (hK : 3 ≤ K)
    (c : ℕ → ℂ) {B : ℝ}
    (hgrid : ∀ (j : Fin Mgrid) (l : Fin K),
      (Complex.exp (-((2 * Real.pi * (l : ℝ) / (K : ℝ) : ℝ) * Complex.I)) *
        trigPoly n c (Complex.exp ((2 * Real.pi * (j : ℝ) / (Mgrid : ℝ) : ℝ) * Complex.I))).re ≤ B) :
    ∀ z : ℂ, ‖z‖ = 1 →
      (1 - Real.exp 1 * (n : ℝ) * Real.pi / (Mgrid : ℝ)) * Real.cos (Real.pi / (K : ℝ)) *
        ‖trigPoly n c z‖ ≤ B := by
  obtain ⟨θ₀, hθ₀⟩ := exists_max_trigPoly_on_circle n c
  set M : ℝ := ‖trigPoly n c (Complex.exp ((θ₀ : ℂ) * Complex.I))‖
  have hcircle : ∀ z : ℂ, ‖z‖ = 1 → ‖trigPoly n c z‖ ≤ M := by
    intro z hz
    have hz_eq : z = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      have := (Complex.norm_mul_exp_arg_mul_I z).symm
      rw [hz, Complex.ofReal_one, one_mul] at this
      exact this
    rw [hz_eq]
    exact hθ₀ (Complex.arg z)
  obtain ⟨j, m, hjm⟩ := exists_nearest_grid_angle hM θ₀
  set θ_j : ℝ := 2 * Real.pi * (j : ℝ) / (Mgrid : ℝ)
  have hexp_per : Complex.exp (((θ_j + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ_j : ℂ) * Complex.I) := by
    have : ((θ_j + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I =
        (θ_j : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hlip := norm_trigPoly_exp_sub_le hn c hcircle θ₀ (θ_j + 2 * Real.pi * (m : ℝ))
  rw [hexp_per] at hlip
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hlip' : ‖trigPoly n c (Complex.exp ((θ₀ : ℂ) * Complex.I)) -
      trigPoly n c (Complex.exp ((θ_j : ℂ) * Complex.I))‖ ≤
      Real.exp 1 * (n : ℝ) * Real.pi / (Mgrid : ℝ) * M := by
    have h1 := hlip.trans (mul_le_mul_of_nonneg_left hjm (by positivity))
    calc _ ≤ Real.exp 1 * (n : ℝ) * M * (Real.pi / (Mgrid : ℝ)) := h1
      _ = Real.exp 1 * (n : ℝ) * Real.pi / (Mgrid : ℝ) * M := by ring
  have hnorm_j : (1 - Real.exp 1 * (n : ℝ) * Real.pi / (Mgrid : ℝ)) * M ≤
      ‖trigPoly n c (Complex.exp ((θ_j : ℂ) * Complex.I))‖ := by
    have htri : M - ‖trigPoly n c (Complex.exp ((θ_j : ℂ) * Complex.I))‖ ≤
        ‖trigPoly n c (Complex.exp ((θ₀ : ℂ) * Complex.I)) -
          trigPoly n c (Complex.exp ((θ_j : ℂ) * Complex.I))‖ :=
      norm_sub_norm_le _ _
    linarith
  obtain ⟨l, hl⟩ := exists_direction_re_ge hK (trigPoly n c (Complex.exp ((θ_j : ℂ) * Complex.I)))
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / (K : ℝ)) := by
    apply Real.cos_nonneg_of_mem_Icc
    have hKge3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
    constructor
    · linarith [Real.pi_pos, div_nonneg Real.pi_pos.le (by linarith : (0 : ℝ) ≤ K)]
    · rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < K) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
  have hMB : (1 - Real.exp 1 * (n : ℝ) * Real.pi / (Mgrid : ℝ)) *
      Real.cos (Real.pi / (K : ℝ)) * M ≤ B := by
    calc (1 - Real.exp 1 * (n : ℝ) * Real.pi / (Mgrid : ℝ)) *
          Real.cos (Real.pi / (K : ℝ)) * M
        = Real.cos (Real.pi / (K : ℝ)) *
          ((1 - Real.exp 1 * (n : ℝ) * Real.pi / (Mgrid : ℝ)) * M) := by ring
      _ ≤ Real.cos (Real.pi / (K : ℝ)) *
          ‖trigPoly n c (Complex.exp ((θ_j : ℂ) * Complex.I))‖ :=
          mul_le_mul_of_nonneg_left hnorm_j hcos_nonneg
      _ ≤ (Complex.exp (-((2 * Real.pi * (l : ℝ) / (K : ℝ) : ℝ) * Complex.I)) *
            trigPoly n c (Complex.exp ((θ_j : ℂ) * Complex.I))).re := hl
      _ ≤ B := hgrid j l
  intro z hz
  have hcoeff_or : 0 ≤ (1 - Real.exp 1 * (n : ℝ) * Real.pi / (Mgrid : ℝ)) *
      Real.cos (Real.pi / (K : ℝ)) ∨
      (1 - Real.exp 1 * (n : ℝ) * Real.pi / (Mgrid : ℝ)) *
      Real.cos (Real.pi / (K : ℝ)) < 0 := le_or_gt _ _
  rcases hcoeff_or with hc_nn | hc_neg
  · exact (mul_le_mul_of_nonneg_left (hcircle z hz) hc_nn).trans hMB
  · have hB_nn : 0 ≤ B := by
      have h0 : 0 ≤ ‖trigPoly n c (Complex.exp ((θ_j : ℂ) * Complex.I))‖ := norm_nonneg _
      have := mul_nonneg hcos_nonneg h0
      linarith [hl, hgrid j l]
    exact (mul_nonpos_of_nonpos_of_nonneg hc_neg.le (norm_nonneg _)).trans hB_nn

end BernsteinGrid

end RandomPoly
