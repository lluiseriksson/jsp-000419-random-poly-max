import RandomPoly.Elementary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

open scoped BigOperators Classical
open Real Complex Finset Filter

namespace RandomPoly

/-!
# Finite Uniform Sign Space, Hoeffding Bound, and Polynomial-Decay Upper Bound

Establishes the sharp upper tail bound for the maximum modulus on the unit circle
of a random ±1 polynomial of length `n`:
for every `0 < δ ≤ 1`, eventually
`P(max_{|z|=1} |f_n(z)| > (1 + δ) √(n log n)) ≤ n^(-δ/4)`.
-/

section FiniteSigns

/-- Finite probability space of `n` independent ±1 signs. -/
abbrev Signs (n : ℕ) := Fin n → Bool

/-- Maps `Bool` to `±1` in `ℝ`. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sign_true : sign true = 1 := rfl
@[simp] lemma sign_false : sign false = -1 := rfl

lemma sign_sq (b : Bool) : (sign b) ^ 2 = 1 := by
  cases b <;> norm_num [sign]

lemma abs_sign (b : Bool) : |sign b| = 1 := by
  cases b <;> norm_num [sign]

/-- Uniform expectation on `Signs n`. -/
noncomputable def E_fin (n : ℕ) (f : Signs n → ℝ) : ℝ :=
  (∑ ε : Signs n, f ε) / (2 : ℝ) ^ n

/-- Uniform probability of an event on `Signs n`. -/
noncomputable def prob_fin (n : ℕ) (P : Signs n → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n

lemma E_fin_nonneg {n : ℕ} {f : Signs n → ℝ} (hf : ∀ ε, 0 ≤ f ε) : 0 ≤ E_fin n f :=
  div_nonneg (Finset.sum_nonneg fun ε _ => hf ε) (by positivity)

lemma E_fin_const (n : ℕ) (c : ℝ) : E_fin n (fun _ => c) = c := by
  unfold E_fin
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

lemma E_fin_add {n : ℕ} (f g : Signs n → ℝ) :
    E_fin n (fun ε => f ε + g ε) = E_fin n f + E_fin n g := by
  unfold E_fin
  rw [Finset.sum_add_distrib, add_div]

lemma E_fin_sub {n : ℕ} (f g : Signs n → ℝ) :
    E_fin n (fun ε => f ε - g ε) = E_fin n f - E_fin n g := by
  unfold E_fin
  rw [Finset.sum_sub_distrib, sub_div]

lemma E_fin_mul_const {n : ℕ} (c : ℝ) (f : Signs n → ℝ) :
    E_fin n (fun ε => c * f ε) = c * E_fin n f := by
  unfold E_fin
  rw [← Finset.mul_sum, mul_div_assoc]

lemma E_fin_mono {n : ℕ} {f g : Signs n → ℝ} (h : ∀ ε, f ε ≤ g ε) :
    E_fin n f ≤ E_fin n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ε _ => h ε) (by positivity)

lemma E_fin_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Signs n → ℝ) :
    E_fin n (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, E_fin n (f i) := by
  unfold E_fin
  rw [Finset.sum_comm, Finset.sum_div]

lemma prob_fin_nonneg (n : ℕ) (P : Signs n → Prop) : 0 ≤ prob_fin n P := by
  unfold prob_fin
  positivity

lemma prob_fin_mono {n : ℕ} {P Q : Signs n → Prop} (h : ∀ ε, P ε → Q ε) :
    prob_fin n P ≤ prob_fin n Q := by
  unfold prob_fin
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q := by
    intro ε hε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
    exact h ε hε
  exact_mod_cast Finset.card_le_card hsub

lemma prob_fin_le_E_fin_div {n : ℕ} {P : Signs n → Prop} {f : Signs n → ℝ} {t : ℝ}
    (ht : 0 < t) (hf : ∀ ε, 0 ≤ f ε) (hP : ∀ ε, P ε → t ≤ f ε) :
    prob_fin n P ≤ E_fin n f / t := by
  unfold prob_fin E_fin
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ((Finset.univ.filter P).card : ℝ) * t ≤ ∑ ε ∈ Finset.univ.filter P, f ε := by
    calc ((Finset.univ.filter P).card : ℝ) * t
        = ∑ _ε ∈ Finset.univ.filter P, t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ε ∈ Finset.univ.filter P, f ε :=
          Finset.sum_le_sum fun ε hε => hP ε (Finset.mem_filter.mp hε).2
  have h2 : ∑ ε ∈ Finset.univ.filter P, f ε ≤ ∑ ε : Signs n, f ε :=
    Finset.sum_le_univ_sum_of_nonneg hf
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  nlinarith

lemma prob_fin_exists_le {n : ℕ} {ι : Type*} [Fintype ι] (P : ι → Signs n → Prop) :
    prob_fin n (fun ε => ∃ i : ι, P i ε) ≤ ∑ i : ι, prob_fin n (P i) := by
  unfold prob_fin
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_sum]
  refine Nat.cast_le.mpr ((Finset.card_le_card ?_).trans Finset.card_biUnion_le)
  intro ε hε
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hε ⊢
  exact hε

/-- Fundamental independence identity: the expectation of a coordinatewise product
on `Signs n` equals the product of the coordinate expectations. -/
lemma E_fin_prod {n : ℕ} (g : Fin n → Bool → ℝ) :
    E_fin n (fun ε => ∏ k : Fin n, g k (ε k)) =
      ∏ k : Fin n, ((g k true + g k false) / 2) := by
  unfold E_fin
  have hsum : ∑ ε : Signs n, ∏ k : Fin n, g k (ε k) =
      ∏ k : Fin n, (g k true + g k false) := by
    have h := (Fintype.prod_sum (fun k (b : Bool) => g k b)).symm
    convert h using 2 with k
    simp
  rw [hsum, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact moment generating function of a Rademacher linear combination. -/
lemma E_fin_exp_sum {n : ℕ} (c : Fin n → ℝ) :
    E_fin n (fun ε => Real.exp (∑ k : Fin n, sign (ε k) * c k)) =
      ∏ k : Fin n, Real.cosh (c k) := by
  have hexp : ∀ ε : Signs n, Real.exp (∑ k : Fin n, sign (ε k) * c k) =
      ∏ k : Fin n, Real.exp (sign (ε k) * c k) := fun ε => Real.exp_sum _ _
  simp_rw [hexp]
  rw [E_fin_prod (fun k b => Real.exp (sign b * c k))]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [sign, Real.cosh_eq]

/-- Sub-Gaussian MGF bound for a Rademacher linear combination. -/
lemma E_fin_exp_sum_le {n : ℕ} (c : Fin n → ℝ) :
    E_fin n (fun ε => Real.exp (∑ k : Fin n, sign (ε k) * c k)) ≤
      Real.exp ((∑ k : Fin n, (c k) ^ 2) / 2) := by
  rw [E_fin_exp_sum]
  have h1 : ∏ k : Fin n, Real.cosh (c k) ≤ ∏ k : Fin n, Real.exp ((c k) ^ 2 / 2) := by
    refine Finset.prod_le_prod (fun k _ => (Real.cosh_pos _).le) fun k _ => ?_
    exact cosh_le_exp_half_sq (c k)
  rw [← Real.exp_sum, ← Finset.sum_div] at h1
  exact h1

/-- Hoeffding tail inequality on `Signs n`. -/
lemma hoeffding_fin {n : ℕ} (c : Fin n → ℝ) {t V : ℝ} (ht : 0 < t) (hV : 0 < V)
    (hc : ∑ k : Fin n, (c k) ^ 2 ≤ V) :
    prob_fin n (fun ε => t ≤ ∑ k : Fin n, sign (ε k) * c k) ≤
      Real.exp (-(t ^ 2 / (2 * V))) := by
  set lam : ℝ := t / V
  have hlam : 0 < lam := div_pos ht hV
  have hmarkov := prob_fin_le_E_fin_div (n := n)
    (P := fun ε => t ≤ ∑ k : Fin n, sign (ε k) * c k)
    (f := fun ε => Real.exp (∑ k : Fin n, sign (ε k) * (lam * c k)))
    (t := Real.exp (lam * t))
    (Real.exp_pos _)
    (fun _ => (Real.exp_pos _).le)
    (fun ε hε => by
      apply Real.exp_le_exp.mpr
      have hrew : ∑ k : Fin n, sign (ε k) * (lam * c k) =
          lam * ∑ k : Fin n, sign (ε k) * c k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hε hlam.le)
  have hmgf := E_fin_exp_sum_le (fun k => lam * c k)
  have hsum_sq : ∑ k : Fin n, (lam * c k) ^ 2 ≤ lam ^ 2 * V := by
    have : ∑ k : Fin n, (lam * c k) ^ 2 = lam ^ 2 * ∑ k : Fin n, (c k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg lam)
  calc prob_fin n (fun ε => t ≤ ∑ k : Fin n, sign (ε k) * c k)
      ≤ E_fin n (fun ε => Real.exp (∑ k : Fin n, sign (ε k) * (lam * c k))) /
          Real.exp (lam * t) := hmarkov
    _ ≤ Real.exp ((∑ k : Fin n, (lam * c k) ^ 2) / 2) / Real.exp (lam * t) :=
        div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ ≤ Real.exp (lam ^ 2 * V / 2) / Real.exp (lam * t) := by
        apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
        exact Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (lam ^ 2 * V / 2 - lam * t) := (Real.exp_sub _ _).symm
    _ = Real.exp (-(t ^ 2 / (2 * V))) := by
        congr 1
        dsimp only [lam]
        field_simp
        ring

end FiniteSigns

section PolyFin

/-- Finite random ±1 polynomial of length `n`: `∑_{k=0}^{n-1} ε_k z^k`. -/
def polyFin (n : ℕ) (ε : Signs n) (z : ℂ) : ℂ :=
  trigPoly n (fun k => if h : k < n then (sign (ε ⟨k, h⟩) : ℂ) else 0) z

/-- Maximum modulus of `polyFin n ε` on the unit circle. -/
noncomputable def supModFin (n : ℕ) (ε : Signs n) : ℝ :=
  sSup ((fun z : ℂ => ‖polyFin n ε z‖) '' Metric.sphere (0 : ℂ) 1)

lemma continuous_polyFin (n : ℕ) (ε : Signs n) : Continuous (polyFin n ε) :=
  (differentiable_trigPoly _ _).continuous

lemma bddAbove_polyFin_sphere (n : ℕ) (ε : Signs n) :
    BddAbove ((fun z : ℂ => ‖polyFin n ε z‖) '' Metric.sphere (0 : ℂ) 1) :=
  ((isCompact_sphere (0 : ℂ) 1).image (continuous_polyFin n ε).norm).bddAbove

lemma nonempty_polyFin_sphere (n : ℕ) (ε : Signs n) :
    ((fun z : ℂ => ‖polyFin n ε z‖) '' Metric.sphere (0 : ℂ) 1).Nonempty :=
  ⟨‖polyFin n ε 1‖, 1, by simp, rfl⟩

lemma norm_polyFin_le_supModFin {n : ℕ} (ε : Signs n) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖polyFin n ε z‖ ≤ supModFin n ε :=
  le_csSup (bddAbove_polyFin_sphere n ε) ⟨z, by simpa using hz, rfl⟩

lemma supModFin_le_iff {n : ℕ} (ε : Signs n) {B : ℝ} :
    supModFin n ε ≤ B ↔ ∀ z : ℂ, ‖z‖ = 1 → ‖polyFin n ε z‖ ≤ B := by
  constructor
  · intro h z hz
    exact (norm_polyFin_le_supModFin ε hz).trans h
  · intro h
    apply csSup_le (nonempty_polyFin_sphere n ε)
    rintro _ ⟨z, hz, rfl⟩
    exact h z (by simpa using hz)

lemma supModFin_nonneg (n : ℕ) (ε : Signs n) : 0 ≤ supModFin n ε :=
  (norm_nonneg _).trans (norm_polyFin_le_supModFin ε norm_one)

lemma polyFin_re_eq_sum_cos (n : ℕ) (ε : Signs n) (θ φ : ℝ) :
    (Complex.exp (-((φ : ℂ) * Complex.I)) *
      polyFin n ε (Complex.exp ((θ : ℂ) * Complex.I))).re =
      ∑ k : Fin n, sign (ε k) * Real.cos ((k : ℝ) * θ - φ) := by
  unfold polyFin trigPoly
  rw [Finset.mul_sum, Complex.re_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [k.isLt, ↓reduceDIte]
  have hpow : Complex.exp ((θ : ℂ) * Complex.I) ^ (k : ℕ) =
      Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  have hmul : Complex.exp (-((φ : ℂ) * Complex.I)) *
      ((sign (ε k) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ (k : ℕ)) =
      (sign (ε k) : ℂ) * Complex.exp ((((k : ℝ) * θ - φ : ℝ) : ℂ) * Complex.I) := by
    rw [hpow, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

end PolyFin

section UpperBoundHelpers

/-- Elementary quadratic lower bound on cosine: `1 - x^2 / 2 ≤ cos x` for all `x : ℝ`. -/
lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices h : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have := h (-x) (neg_nonneg.mpr hx)
      simpa [Real.cos_neg] using this
  intro u hu
  have hsin : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t - Real.sin t) t := by
    intro t
    have h1 := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
      have ha : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      exact (ha.fun_sub hb).congr_deriv (by ring)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous (fun t => (hf_deriv t).differentiableAt)).continuousOn
    · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hf_deriv t).deriv]
      linarith [hsin t (Set.mem_Ioi.mp ht).le]
  have h0 : f 0 ≤ f u := hmono Set.self_mem_Ici hu hu
  simp only [f, Real.cos_zero, zero_pow two_ne_zero, zero_div, sub_zero, sub_self] at h0
  linarith

/-- Jordan's inequality on `[0, π / 2]`: `(2 / π) * x ≤ sin x`. -/
lemma two_div_pi_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x :=
  Real.mul_le_sin hx0 hx1

/-- Counting uniform grid points `j : Fin M` with `|sin(2π j / M)| < s`:
at most `s * M + 4` indices satisfy this inequality. -/
lemma card_filter_abs_sin_lt {M : ℕ} (hM : 1 ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    ((Finset.univ.filter fun j : Fin M =>
      |Real.sin (2 * Real.pi * (j : ℝ) / (M : ℝ))| < s).card : ℝ) ≤ s * (M : ℝ) + 4 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set k : ℕ := Nat.floor (s * (M : ℝ) / 4)
  have hk_le : (k : ℝ) ≤ s * (M : ℝ) / 4 := Nat.floor_le (by positivity)
  have hlt_k1 : s * (M : ℝ) / 4 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  let S1 : Finset (Fin M) := Finset.univ.filter fun j => j.val ≤ k
  let S2 : Finset (Fin M) := Finset.univ.filter fun j =>
    M / 2 - k ≤ j.val ∧ j.val ≤ M / 2 + k + 1
  let S3 : Finset (Fin M) := Finset.univ.filter fun j => M - (k + 1) ≤ j.val
  have hsub : (Finset.univ.filter fun j : Fin M =>
      |Real.sin (2 * Real.pi * (j : ℝ) / (M : ℝ))| < s) ⊆ S1 ∪ (S2 ∪ S3) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hsin : |Real.sin (2 * Real.pi * (j : ℝ) / (M : ℝ))| < s := hj.2
    set θ : ℝ := 2 * Real.pi * (j : ℝ) / (M : ℝ)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ2pi : θ < 2 * Real.pi := by
      dsimp only [θ]
      have hjlt : (j : ℝ) < M := Nat.cast_lt.mpr j.isLt
      rw [div_lt_iff₀ hMpos]
      nlinarith [Real.pi_pos]
    by_cases h1 : θ ≤ Real.pi / 2
    · apply Finset.mem_union_left
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hge : (2 / Real.pi) * θ ≤ Real.sin θ := two_div_pi_mul_le_sin hθ0 h1
      have hsin_nn : 0 ≤ Real.sin θ := (by positivity : (0 : ℝ) ≤ (2 / Real.pi) * θ).trans hge
      rw [abs_of_nonneg hsin_nn] at hsin
      have hj_real : (j : ℝ) < s * (M : ℝ) / 4 := by
        have hrew : (2 / Real.pi) * θ = 4 * (j : ℝ) / (M : ℝ) := by
          dsimp only [θ]; field_simp [Real.pi_pos.ne']; ring
        rw [hrew] at hge
        have : 4 * (j : ℝ) / (M : ℝ) < s := hge.trans_lt hsin
        rw [div_lt_iff₀ hMpos] at this
        linarith
      have : (j.val : ℝ) < (k : ℝ) + 1 := hj_real.trans hlt_k1
      have : j.val < k + 1 := by exact_mod_cast this
      omega
    · by_cases h2 : θ ≤ Real.pi
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hge : (2 / Real.pi) * (Real.pi - θ) ≤ Real.sin (Real.pi - θ) :=
          two_div_pi_mul_le_sin (by linarith) (by linarith)
        rw [Real.sin_pi_sub] at hge
        have hsin_nn : 0 ≤ Real.sin θ := (by positivity : (0 : ℝ) ≤ (2 / Real.pi) * (Real.pi - θ)).trans hge
        rw [abs_of_nonneg hsin_nn] at hsin
        have hrew : (2 / Real.pi) * (Real.pi - θ) = 2 - 4 * (j : ℝ) / (M : ℝ) := by
          dsimp only [θ]; field_simp [Real.pi_pos.ne']; ring
        rw [hrew] at hge
        have hlt1 : 2 - 4 * (j : ℝ) / (M : ℝ) < s := hge.trans_lt hsin
        have hj_ge : (M : ℝ) / 2 - s * (M : ℝ) / 4 < (j : ℝ) := by
          have := mul_lt_mul_of_pos_right hlt1 hMpos
          field_simp at this
          linarith
        have hj_le : (j : ℝ) ≤ (M : ℝ) / 2 := by
          dsimp only [θ] at h2
          rw [div_le_iff₀ hMpos] at h2
          nlinarith [Real.pi_pos]
        have hdiv_ge : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
          have : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
          have : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
          linarith
        have hdiv_le : (M : ℝ) / 2 ≤ ((M / 2 : ℕ) : ℝ) + 1 / 2 := by
          have : M ≤ 2 * (M / 2) + 1 := by omega
          have : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith
        have hlow : ((M / 2 : ℕ) : ℝ) - ((k : ℝ) + 1) < (j.val : ℝ) := by linarith
        have hlow_nat : M / 2 - k ≤ j.val := by
          by_cases hkM : k ≤ M / 2
          · have hcast : ((M / 2 - k : ℕ) : ℝ) = ((M / 2 : ℕ) : ℝ) - (k : ℝ) :=
              Nat.cast_sub hkM
            have : ((M / 2 - k : ℕ) : ℝ) < (j.val : ℝ) + 1 := by linarith
            have : M / 2 - k < j.val + 1 := by exact_mod_cast this
            omega
          · omega
        have hup_nat : j.val ≤ M / 2 + k + 1 := by
          have : (j.val : ℝ) < ((M / 2 : ℕ) : ℝ) + 1 := by linarith
          have : j.val < M / 2 + 1 := by exact_mod_cast this
          omega
        exact ⟨hlow_nat, hup_nat⟩
      · by_cases h3 : θ ≤ 3 * Real.pi / 2
        · apply Finset.mem_union_right
          apply Finset.mem_union_left
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hge : (2 / Real.pi) * (θ - Real.pi) ≤ Real.sin (θ - Real.pi) :=
            two_div_pi_mul_le_sin (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at hge
          have habs_ge : (2 / Real.pi) * (θ - Real.pi) ≤ |Real.sin θ| := by
            have h1' : (2 / Real.pi) * (θ - Real.pi) ≤ -Real.sin θ := hge
            exact h1'.trans (neg_le_abs _)
          have hrew : (2 / Real.pi) * (θ - Real.pi) = 4 * (j : ℝ) / (M : ℝ) - 2 := by
            dsimp only [θ]; field_simp [Real.pi_pos.ne']; ring
          rw [hrew] at habs_ge
          have hlt1 : 4 * (j : ℝ) / (M : ℝ) - 2 < s := habs_ge.trans_lt hsin
          have hj_le : (j : ℝ) < (M : ℝ) / 2 + s * (M : ℝ) / 4 := by
            have := mul_lt_mul_of_pos_right hlt1 hMpos
            field_simp at this
            linarith
          have hj_ge : (M : ℝ) / 2 < (j : ℝ) := by
            dsimp only [θ] at h2
            push Not at h2
            rw [lt_div_iff₀ hMpos] at h2
            nlinarith [Real.pi_pos]
          have hdiv_ge : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
            have : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
            have : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
            linarith
          have hdiv_le : (M : ℝ) / 2 ≤ ((M / 2 : ℕ) : ℝ) + 1 / 2 := by
            have : M ≤ 2 * (M / 2) + 1 := by omega
            have : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
            linarith
          have hlow_nat : M / 2 - k ≤ j.val := by
            have : ((M / 2 : ℕ) : ℝ) < (j.val : ℝ) := by linarith
            have : M / 2 < j.val := by exact_mod_cast this
            omega
          have hup_nat : j.val ≤ M / 2 + k + 1 := by
            have : (j.val : ℝ) < ((M / 2 + k + 1 : ℕ) : ℝ) + 1 := by
              push_cast; linarith
            have : j.val < M / 2 + k + 2 := by exact_mod_cast this
            omega
          exact ⟨hlow_nat, hup_nat⟩
        · apply Finset.mem_union_right
          apply Finset.mem_union_right
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hge : (2 / Real.pi) * (2 * Real.pi - θ) ≤ Real.sin (2 * Real.pi - θ) :=
            two_div_pi_mul_le_sin (by linarith) (by linarith)
          rw [Real.sin_two_pi_sub] at hge
          have habs_ge : (2 / Real.pi) * (2 * Real.pi - θ) ≤ |Real.sin θ| :=
            hge.trans (neg_le_abs _)
          have hrew : (2 / Real.pi) * (2 * Real.pi - θ) = 4 - 4 * (j : ℝ) / (M : ℝ) := by
            dsimp only [θ]; field_simp [Real.pi_pos.ne']; ring
          rw [hrew] at habs_ge
          have hlt1 : 4 - 4 * (j : ℝ) / (M : ℝ) < s := habs_ge.trans_lt hsin
          have hj_ge : (M : ℝ) - s * (M : ℝ) / 4 < (j : ℝ) := by
            have := mul_lt_mul_of_pos_right hlt1 hMpos
            field_simp at this
            linarith
          by_cases hkM : k + 1 ≤ M
          · have hcast : ((M - (k + 1) : ℕ) : ℝ) = (M : ℝ) - ((k : ℝ) + 1) := by
              rw [Nat.cast_sub hkM]; push_cast; ring
            have : ((M - (k + 1) : ℕ) : ℝ) < (j.val : ℝ) := by linarith
            have : M - (k + 1) < j.val := by exact_mod_cast this
            omega
          · omega
  have hcard1 : S1.card ≤ k + 1 := by
    have hsub1 : S1.image Fin.val ⊆ Finset.range (k + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.card_image_of_injective S1 Fin.val_injective]
    exact (Finset.card_le_card hsub1).trans (by simp)
  have hcard2 : S2.card ≤ 2 * k + 2 := by
    have hsub2 : S2.image Fin.val ⊆ Finset.Icc (M / 2 - k) (M / 2 + k + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj
      exact Finset.mem_Icc.mpr hj.2
    rw [← Finset.card_image_of_injective S2 Fin.val_injective]
    calc (S2.image Fin.val).card ≤ (Finset.Icc (M / 2 - k) (M / 2 + k + 1)).card :=
          Finset.card_le_card hsub2
      _ = M / 2 + k + 1 + 1 - (M / 2 - k) := Nat.card_Icc _ _
      _ ≤ 2 * k + 2 := by omega
  have hcard3 : S3.card ≤ k + 1 := by
    have hsub3 : S3.image Fin.val ⊆ Finset.Ico (M - (k + 1)) M := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj
      exact Finset.mem_Ico.mpr ⟨hj.2, j.isLt⟩
    rw [← Finset.card_image_of_injective S3 Fin.val_injective]
    calc (S3.image Fin.val).card ≤ (Finset.Ico (M - (k + 1)) M).card :=
          Finset.card_le_card hsub3
      _ = M - (M - (k + 1)) := Nat.card_Ico _ _
      _ ≤ k + 1 := by omega
  have htot : (Finset.univ.filter fun j : Fin M =>
      |Real.sin (2 * Real.pi * (j : ℝ) / (M : ℝ))| < s).card ≤ 4 * k + 4 := by
    calc _ ≤ (S1 ∪ (S2 ∪ S3)).card := Finset.card_le_card hsub
      _ ≤ S1.card + (S2 ∪ S3).card := Finset.card_union_le _ _
      _ ≤ S1.card + (S2.card + S3.card) := by gcongr; exact Finset.card_union_le _ _
      _ ≤ (k + 1) + ((2 * k + 2) + (k + 1)) := by omega
      _ = 4 * k + 4 := by ring
  have htot_real : ((Finset.univ.filter fun j : Fin M =>
      |Real.sin (2 * Real.pi * (j : ℝ) / (M : ℝ))| < s).card : ℝ) ≤ 4 * (k : ℝ) + 4 := by
    exact_mod_cast htot
  linarith

/-- Eventually `(log x)^a ≤ x^b` for any `a ≥ 0` and `b > 0`, as `x : ℕ → ∞`. -/
lemma eventually_log_pow_le_rpow (C : ℝ) (a : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, C * (Real.log (n : ℝ)) ^ a ≤ (n : ℝ) ^ b := by
  have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ a / x ^ b) atTop (nhds 0) :=
    isLittleO_log_rpow_rpow_atTop (a : ℝ) hb |>.tendsto_div_nhds_zero |>.congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [Real.rpow_natCast])
  have hlim_nat : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ a / (n : ℝ) ^ b) atTop (nhds 0) :=
    hlim.comp tendsto_natCast_atTop_atTop
  have hlimC : Tendsto (fun n : ℕ => C * ((Real.log (n : ℝ)) ^ a / (n : ℝ) ^ b)) atTop (nhds 0) := by
    simpa using hlim_nat.const_mul C
  filter_upwards [hlimC.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 2] with n hn hn2
  have hnpos : (0 : ℝ) < (n : ℝ) ^ b := Real.rpow_pos_of_pos (by positivity) b
  have hmul : C * (Real.log (n : ℝ)) ^ a / (n : ℝ) ^ b < 1 := by
    simpa [mul_div_assoc] using hn
  exact ((div_lt_one hnpos).mp hmul).le

end UpperBoundHelpers

section MainUpperBound

/-- Fixed-`n` discretization and Hoeffding union bound for `upper_bound_prob`. -/
private lemma upper_bound_fixed_n {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {n Mgrid K C_grid : ℕ} (hn3 : 3 ≤ n) (hK3 : 3 ≤ K) (hC1 : 1 ≤ C_grid)
    (hMgrid_def : Mgrid = n * C_grid)
    (hfactor : 1 + 0.3 * δ ≤ (1 - Real.exp 1 * Real.pi / (C_grid : ℝ)) *
      Real.cos (Real.pi / (K : ℝ)) * (1 + δ))
    (hlog_small : 1 / (Real.log (n : ℝ)) ^ 2 ≤ δ / 10)
    (hbulk_const : 2 * (K : ℝ) * (C_grid : ℝ) ≤ (n : ℝ) ^ (0.2 * δ))
    (hnear_log : 4 * (K : ℝ) * (C_grid : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (hnear_const : 16 * (K : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)) :
    prob_fin n (fun ε => (1 + δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < supModFin n ε) ≤
      (n : ℝ) ^ (-(δ / 4)) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hKpos : (0 : ℝ) < K := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hMgrid1 : 1 ≤ Mgrid := by rw [hMgrid_def]; exact Nat.mul_pos hn1 hC1
  set B : ℝ := (1 + 0.3 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hBpos : 0 < B := by positivity
  let cellEvent : Fin Mgrid → Fin K → Signs n → Prop := fun j l ε =>
    B ≤ ∑ k : Fin n, sign (ε k) *
      Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (Mgrid : ℝ)) -
        (2 * Real.pi * (l : ℝ) / (K : ℝ)))
  have himp : ∀ ε : Signs n,
      (1 + δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < supModFin n ε →
      ∃ p : Fin Mgrid × Fin K, cellEvent p.1 p.2 ε := by
    intro ε hsup
    by_contra hno
    push Not at hno
    have hgrid_le : ∀ (j : Fin Mgrid) (l : Fin K),
        (Complex.exp (-((2 * Real.pi * (l : ℝ) / (K : ℝ) : ℝ) * Complex.I)) *
          polyFin n ε (Complex.exp ((2 * Real.pi * (j : ℝ) / (Mgrid : ℝ) : ℝ) * Complex.I))).re ≤ B := by
      intro j l
      rw [polyFin_re_eq_sum_cos]
      exact le_of_not_ge (hno (j, l))
    have hall := max_modulus_le_of_grid_re_le hn1 hMgrid1 hK3
      (fun k => if h : k < n then (sign (ε ⟨k, h⟩) : ℂ) else 0) hgrid_le
    have hMgrid_eq : Real.exp 1 * (n : ℝ) * Real.pi / (Mgrid : ℝ) =
        Real.exp 1 * Real.pi / (C_grid : ℝ) := by
      rw [hMgrid_def, Nat.cast_mul]
      field_simp [hnpos.ne']
    have hcoeff_pos : 0 < (1 - Real.exp 1 * Real.pi / (C_grid : ℝ)) *
        Real.cos (Real.pi / (K : ℝ)) := by
      have : 0 < 1 + 0.3 * δ := by linarith
      have : 0 < 1 + δ := by linarith
      nlinarith
    have hsup_le : supModFin n ε ≤ (1 + δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [supModFin_le_iff]
      intro z hz
      have hz_le := hall z hz
      rw [hMgrid_eq] at hz_le
      have h1 : (1 - Real.exp 1 * Real.pi / (C_grid : ℝ)) * Real.cos (Real.pi / (K : ℝ)) *
          ‖polyFin n ε z‖ ≤ (1 - Real.exp 1 * Real.pi / (C_grid : ℝ)) *
            Real.cos (Real.pi / (K : ℝ)) * ((1 + δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
        calc _ ≤ B := hz_le
          _ = (1 + 0.3 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := rfl
          _ ≤ (1 - Real.exp 1 * Real.pi / (C_grid : ℝ)) * Real.cos (Real.pi / (K : ℝ)) *
              (1 + δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hfactor (Real.sqrt_nonneg _)
          _ = _ := by ring
      exact le_of_mul_le_mul_left h1 hcoeff_pos
    linarith
  have hunion : prob_fin n (fun ε => (1 + δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < supModFin n ε) ≤
      ∑ j : Fin Mgrid, ∑ l : Fin K, prob_fin n (cellEvent j l) := by
    have h := (prob_fin_mono himp).trans (prob_fin_exists_le (fun p : Fin Mgrid × Fin K => cellEvent p.1 p.2))
    rwa [Fintype.sum_prod_type] at h
  set s : ℝ := (Real.log (n : ℝ)) ^ 2 / (n : ℝ)
  have hs_pos : 0 < s := by positivity
  set S_near : Finset (Fin Mgrid) :=
    Finset.univ.filter fun j : Fin Mgrid => |Real.sin (2 * Real.pi * (j : ℝ) / (Mgrid : ℝ))| < s
  have hsplit : ∑ j : Fin Mgrid, ∑ l : Fin K, prob_fin n (cellEvent j l) =
      (∑ j ∈ Finset.univ \ S_near, ∑ l : Fin K, prob_fin n (cellEvent j l)) +
      (∑ j ∈ S_near, ∑ l : Fin K, prob_fin n (cellEvent j l)) :=
    (Finset.sum_sdiff (f := fun j => ∑ l : Fin K, prob_fin n (cellEvent j l))
      (Finset.subset_univ S_near)).symm
  -- 1. Bulk bound
  have hbulk_each : ∀ j ∈ Finset.univ \ S_near, ∀ l : Fin K,
      prob_fin n (cellEvent j l) ≤ (n : ℝ) ^ (-(1 + 0.45 * δ)) := by
    intro j hj l
    rw [Finset.mem_sdiff] at hj
    have hnot : ¬ |Real.sin (2 * Real.pi * (j : ℝ) / (Mgrid : ℝ))| < s := by
      intro hlt
      exact hj.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
    have hsin_ge : s ≤ |Real.sin (2 * Real.pi * (j : ℝ) / (Mgrid : ℝ))| := not_lt.mp hnot
    have hsin_ne : Real.sin (2 * Real.pi * (j : ℝ) / (Mgrid : ℝ)) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hsin_ge; linarith
    set θ : ℝ := 2 * Real.pi * (j : ℝ) / (Mgrid : ℝ)
    set φ : ℝ := 2 * Real.pi * (l : ℝ) / (K : ℝ)
    have hvar_dir := abs_sum_cos_sq_sub_half_le n θ φ hsin_ne
    have hsum_eq : ∑ k : Fin n, (Real.cos ((k : ℝ) * θ - φ)) ^ 2 =
        ∑ k ∈ Finset.range n, (Real.cos ((k : ℝ) * θ - φ)) ^ 2 :=
      (Finset.sum_range (fun k : ℕ => (Real.cos ((k : ℝ) * θ - φ)) ^ 2)).symm
    have hvar : ∑ k : Fin n, (Real.cos ((k : ℝ) * θ - φ)) ^ 2 ≤
        (n : ℝ) / 2 * (1 + δ / 10) := by
      rw [hsum_eq]
      have h1 : ∑ k ∈ Finset.range n, (Real.cos ((k : ℝ) * θ - φ)) ^ 2 - (n : ℝ) / 2 ≤
          1 / (2 * |Real.sin θ|) := (le_abs_self _).trans hvar_dir
      have h2 : 1 / (2 * |Real.sin θ|) ≤ 1 / (2 * s) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h3 : 1 / (2 * s) = (n : ℝ) / 2 * (1 / (Real.log (n : ℝ)) ^ 2) := by
        dsimp only [s]; field_simp
      have h4 : (n : ℝ) / 2 * (1 / (Real.log (n : ℝ)) ^ 2) ≤ (n : ℝ) / 2 * (δ / 10) :=
        mul_le_mul_of_nonneg_left hlog_small (by positivity)
      linarith
    have hVpos : 0 < (n : ℝ) / 2 * (1 + δ / 10) := by positivity
    have hhoeff := hoeffding_fin (fun k : Fin n => Real.cos ((k : ℝ) * θ - φ)) hBpos hVpos hvar
    have hexp_le : -(B ^ 2 / (2 * ((n : ℝ) / 2 * (1 + δ / 10)))) ≤
        -(1 + 0.45 * δ) * Real.log (n : ℝ) := by
      have hBsq : B ^ 2 = (1 + 0.3 * δ) ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) := by
        dsimp only [B]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hBsq]
      have hrew : (1 + 0.3 * δ) ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) /
          (2 * ((n : ℝ) / 2 * (1 + δ / 10))) =
          ((1 + 0.3 * δ) ^ 2 / (1 + δ / 10)) * Real.log (n : ℝ) := by
        field_simp [hnpos.ne']
      rw [hrew]
      have hratio : 1 + 0.45 * δ ≤ (1 + 0.3 * δ) ^ 2 / (1 + δ / 10) := by
        rw [le_div_iff₀ (by linarith)]
        have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
        have hid : (1 + 0.3 * δ) ^ 2 - (1 + 0.45 * δ) * (1 + δ / 10) = 0.05 * δ + 0.045 * δ ^ 2 := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_right hratio hlog_pos.le
      linarith
    calc prob_fin n (cellEvent j l)
        ≤ Real.exp (-(B ^ 2 / (2 * ((n : ℝ) / 2 * (1 + δ / 10))))) := hhoeff
      _ ≤ Real.exp (-(1 + 0.45 * δ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = (n : ℝ) ^ (-(1 + 0.45 * δ)) := by
          rw [Real.rpow_def_of_pos hnpos, mul_comm]
  have hbulk_sum : (∑ j ∈ Finset.univ \ S_near, ∑ l : Fin K, prob_fin n (cellEvent j l)) ≤
      (1 / 2) * (n : ℝ) ^ (-(δ / 4)) := by
    have h1 : _ ≤ ∑ _j ∈ Finset.univ \ S_near,
        ∑ _l : Fin K, (n : ℝ) ^ (-(1 + 0.45 * δ)) :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l _ => hbulk_each j hj l
    have hcard_le : ((Finset.univ \ S_near).card : ℝ) ≤ (Mgrid : ℝ) := by
      have : (Finset.univ \ S_near).card ≤ Mgrid := by
        calc _ ≤ (Finset.univ : Finset (Fin Mgrid)).card := Finset.card_le_card Finset.sdiff_subset
          _ = Mgrid := Fintype.card_fin Mgrid
      exact_mod_cast this
    have h2 : ∑ _j ∈ Finset.univ \ S_near,
        ∑ _l : Fin K, (n : ℝ) ^ (-(1 + 0.45 * δ)) ≤
        (Mgrid : ℝ) * (K : ℝ) * (n : ℝ) ^ (-(1 + 0.45 * δ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have : (0 : ℝ) ≤ (K : ℝ) * (n : ℝ) ^ (-(1 + 0.45 * δ)) := by positivity
      calc ((Finset.univ \ S_near).card : ℝ) *
            ((K : ℝ) * (n : ℝ) ^ (-(1 + 0.45 * δ)))
          ≤ (Mgrid : ℝ) * ((K : ℝ) * (n : ℝ) ^ (-(1 + 0.45 * δ))) :=
            mul_le_mul_of_nonneg_right hcard_le this
        _ = _ := by ring
    have h3 : (Mgrid : ℝ) * (K : ℝ) * (n : ℝ) ^ (-(1 + 0.45 * δ)) ≤
        (1 / 2) * (n : ℝ) ^ (-(δ / 4)) := by
      have hMcast : (Mgrid : ℝ) = (n : ℝ) * (C_grid : ℝ) := by rw [hMgrid_def]; push_cast; ring
      rw [hMcast]
      have hpow : (n : ℝ) * (n : ℝ) ^ (-(1 + 0.45 * δ)) = (n : ℝ) ^ (-(0.45 * δ)) := by
        calc (n : ℝ) * (n : ℝ) ^ (-(1 + 0.45 * δ))
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 + 0.45 * δ)) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) + -(1 + 0.45 * δ)) := (Real.rpow_add hnpos _ _).symm
          _ = (n : ℝ) ^ (-(0.45 * δ)) := by congr 1; ring
      have hpow2 : (n : ℝ) ^ (0.2 * δ) * (n : ℝ) ^ (-(0.45 * δ)) = (n : ℝ) ^ (-(δ / 4)) := by
        rw [← Real.rpow_add hnpos]
        congr 1; ring
      have hconst_le : (C_grid : ℝ) * (K : ℝ) ≤ (1 / 2) * (n : ℝ) ^ (0.2 * δ) := by linarith
      calc (n : ℝ) * (C_grid : ℝ) * (K : ℝ) * (n : ℝ) ^ (-(1 + 0.45 * δ))
          = ((C_grid : ℝ) * (K : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (-(1 + 0.45 * δ))) := by ring
        _ = ((C_grid : ℝ) * (K : ℝ)) * (n : ℝ) ^ (-(0.45 * δ)) := by rw [hpow]
        _ ≤ ((1 / 2) * (n : ℝ) ^ (0.2 * δ)) * (n : ℝ) ^ (-(0.45 * δ)) :=
            mul_le_mul_of_nonneg_right hconst_le (by positivity)
        _ = (1 / 2) * ((n : ℝ) ^ (0.2 * δ) * (n : ℝ) ^ (-(0.45 * δ))) := by ring
        _ = (1 / 2) * (n : ℝ) ^ (-(δ / 4)) := by rw [hpow2]
    exact h1.trans (h2.trans h3)
  -- 2. Near-0/π bound
  have hnear_each : ∀ (j : Fin Mgrid) (l : Fin K),
      prob_fin n (cellEvent j l) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro j l
    have hvar : ∑ k : Fin n, (Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (Mgrid : ℝ)) -
        (2 * Real.pi * (l : ℝ) / (K : ℝ)))) ^ 2 ≤ (n : ℝ) := by
      calc _ ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ => Real.cos_sq_le_one _
        _ = (n : ℝ) := by simp
    have hhoeff := hoeffding_fin
      (fun k : Fin n => Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (Mgrid : ℝ)) -
        (2 * Real.pi * (l : ℝ) / (K : ℝ)))) hBpos hnpos hvar
    have hexp_le : -(B ^ 2 / (2 * (n : ℝ))) ≤ -(1 / 2 : ℝ) * Real.log (n : ℝ) := by
      have hBsq : B ^ 2 = (1 + 0.3 * δ) ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) := by
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hBsq]
      have hrew : (1 + 0.3 * δ) ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) / (2 * (n : ℝ)) =
          (1 + 0.3 * δ) ^ 2 / 2 * Real.log (n : ℝ) := by field_simp [hnpos.ne']
      rw [hrew]
      have h1 : (1 : ℝ) ≤ (1 + 0.3 * δ) ^ 2 := by
        have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
        have hid : (1 + 0.3 * δ) ^ 2 - 1 = 0.6 * δ + 0.09 * δ ^ 2 := by ring
        linarith
      have h2 : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (1 + 0.3 * δ) ^ 2 / 2 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le
      linarith
    calc prob_fin n (cellEvent j l)
        ≤ Real.exp (-(B ^ 2 / (2 * (n : ℝ)))) := hhoeff
      _ ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_def_of_pos hnpos, mul_comm]
  have hnear_sum : (∑ j ∈ S_near, ∑ l : Fin K, prob_fin n (cellEvent j l)) ≤
      (1 / 2) * (n : ℝ) ^ (-(δ / 4)) := by
    have h1 : _ ≤ ∑ _j ∈ S_near, ∑ _l : Fin K, (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hnear_each j l
    have hcard : (S_near.card : ℝ) ≤ s * (Mgrid : ℝ) + 4 :=
      card_filter_abs_sin_lt hMgrid1 hs_pos.le
    have hsM : s * (Mgrid : ℝ) = (C_grid : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      dsimp only [s]
      rw [hMgrid_def, Nat.cast_mul]
      field_simp [hnpos.ne']
    have hcard' : (S_near.card : ℝ) ≤ (C_grid : ℝ) * (Real.log (n : ℝ)) ^ 2 + 4 := by
      linarith
    have hcount_le : (S_near.card : ℝ) * (K : ℝ) ≤ (1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hprod : (S_near.card : ℝ) * (K : ℝ) ≤
          (K : ℝ) * (C_grid : ℝ) * (Real.log (n : ℝ)) ^ 2 + 4 * (K : ℝ) := by
        nlinarith [hKpos]
      linarith
    have hpow_comb : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
        (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hnpos]
      congr 1; norm_num
    have hpow_mono : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(δ / 4)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
      linarith
    have h2 : ∑ _j ∈ S_near, ∑ _l : Fin K, (n : ℝ) ^ (-(1 / 2 : ℝ)) =
        (S_near.card : ℝ) * (K : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    calc _ ≤ ∑ _j ∈ S_near, ∑ _l : Fin K, (n : ℝ) ^ (-(1 / 2 : ℝ)) := h1
      _ = (S_near.card : ℝ) * (K : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := h2
      _ ≤ ((1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcount_le (by positivity)
      _ = (1 / 2) * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = (1 / 2) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hpow_comb]
      _ ≤ (1 / 2) * (n : ℝ) ^ (-(δ / 4)) :=
          mul_le_mul_of_nonneg_left hpow_mono (by norm_num)
  calc prob_fin n (fun ε => (1 + δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < supModFin n ε)
      ≤ ∑ j : Fin Mgrid, ∑ l : Fin K, prob_fin n (cellEvent j l) := hunion
    _ = (∑ j ∈ Finset.univ \ S_near, ∑ l : Fin K, prob_fin n (cellEvent j l)) +
        (∑ j ∈ S_near, ∑ l : Fin K, prob_fin n (cellEvent j l)) := hsplit
    _ ≤ (1 / 2) * (n : ℝ) ^ (-(δ / 4)) + (1 / 2) * (n : ℝ) ^ (-(δ / 4)) :=
        add_le_add hbulk_sum hnear_sum
    _ = (n : ℝ) ^ (-(δ / 4)) := by ring

/-- Sharp polynomial-decay upper bound for the maximum modulus on the unit circle:
for any `0 < δ ≤ 1`, eventually
`prob_fin n (fun ε => (1 + δ) * √(n log n) < supModFin n ε) ≤ n ^ (-(δ / 4))`. -/
theorem upper_bound_prob {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      prob_fin n (fun ε => (1 + δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < supModFin n ε) ≤
        (n : ℝ) ^ (-(δ / 4)) := by
  let K : ℕ := Nat.ceil (10 / δ) + 3
  let C_grid : ℕ := Nat.ceil (40 / δ) + 1
  have hK3 : 3 ≤ K := by omega
  have hC1 : 1 ≤ C_grid := by omega
  have hKpos : (0 : ℝ) < K := by positivity
  have hCgrid_ge : 40 / δ ≤ (C_grid : ℝ) := by
    have : 40 / δ ≤ (Nat.ceil (40 / δ) : ℝ) := Nat.le_ceil _
    have : (Nat.ceil (40 / δ) : ℝ) ≤ (C_grid : ℝ) := by exact_mod_cast (by omega : Nat.ceil (40 / δ) ≤ C_grid)
    linarith
  have hK_ge : 10 / δ ≤ (K : ℝ) := by
    have : 10 / δ ≤ (Nat.ceil (10 / δ) : ℝ) := Nat.le_ceil _
    have : (Nat.ceil (10 / δ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : Nat.ceil (10 / δ) ≤ K)
    linarith
  have hcosK : 1 - δ / 10 ≤ Real.cos (Real.pi / (K : ℝ)) := by
    have h1 := one_sub_sq_div_two_le_cos (Real.pi / (K : ℝ))
    have hpi_le : Real.pi < 4 := Real.pi_lt_four
    have hpiK : Real.pi / (K : ℝ) ≤ 4 * δ / 10 := by
      rw [div_le_iff₀ hKpos]
      have hmul : 10 ≤ δ * (K : ℝ) := by
        have := (div_le_iff₀ hδ0).mp hK_ge
        linarith
      nlinarith [Real.pi_pos]
    have hsq : (Real.pi / (K : ℝ)) ^ 2 / 2 ≤ δ / 10 := by
      have h2 : (Real.pi / (K : ℝ)) ^ 2 ≤ (4 * δ / 10) ^ 2 :=
        sq_le_sq' (by linarith [div_pos Real.pi_pos hKpos]) hpiK
      nlinarith
    linarith
  have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hfactor : 1 + 0.3 * δ ≤ (1 - Real.exp 1 * Real.pi / (C_grid : ℝ)) *
      Real.cos (Real.pi / (K : ℝ)) * (1 + δ) := by
    have hCpos : (0 : ℝ) < C_grid := by positivity
    have hpi_lt : Real.pi < 3.2 := Real.pi_lt_d2.trans (by norm_num)
    have hgrid_err : Real.exp 1 * Real.pi / (C_grid : ℝ) ≤ δ / 4 := by
      rw [div_le_iff₀ hCpos]
      have hmul : 40 ≤ δ * (C_grid : ℝ) := by
        have := (div_le_iff₀ hδ0).mp hCgrid_ge
        linarith
      have hprod : Real.exp 1 * Real.pi < 10 := by nlinarith [Real.exp_pos 1, Real.pi_pos]
      linarith
    have h1 : 1 - δ / 4 ≤ 1 - Real.exp 1 * Real.pi / (C_grid : ℝ) := by linarith
    have hprod : (1 - δ / 4) * (1 - δ / 10) ≤
        (1 - Real.exp 1 * Real.pi / (C_grid : ℝ)) * Real.cos (Real.pi / (K : ℝ)) :=
      mul_le_mul h1 hcosK (by linarith) (by linarith)
    have hprod2 := mul_le_mul_of_nonneg_right hprod (by linarith : 0 ≤ 1 + δ)
    have hpoly : 1 + 0.3 * δ ≤ (1 - δ / 4) * (1 - δ / 10) * (1 + δ) := by
      have hid : (1 - δ / 4) * (1 - δ / 10) * (1 + δ) - (1 + 0.3 * δ) =
          δ * (0.35 - 0.325 * δ + 0.025 * δ ^ 2) := by ring
      have hpos : 0 ≤ δ * (0.35 - 0.325 * δ + 0.025 * δ ^ 2) :=
        mul_nonneg hδ0.le (by nlinarith [sq_nonneg δ])
      linarith
    exact hpoly.trans hprod2
  -- Asymptotic thresholds for large n
  have hev1 : ∀ᶠ n : ℕ in atTop, 1 / (Real.log (n : ℝ)) ^ 2 ≤ δ / 10 := by
    have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlog.eventually_ge_atTop (Real.sqrt (10 / δ) + 1)] with n hn
    have hpos : 0 < Real.log (n : ℝ) := by linarith [Real.sqrt_nonneg (10 / δ)]
    have hsq : 10 / δ ≤ (Real.log (n : ℝ)) ^ 2 := by
      have h0 : Real.sqrt (10 / δ) ≤ Real.log (n : ℝ) := by linarith
      calc 10 / δ = (Real.sqrt (10 / δ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (Real.log (n : ℝ)) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (10 / δ)]) h0
    rw [div_le_iff₀ (sq_pos_of_pos hpos)]
    have := (div_le_iff₀ hδ0).mp hsq
    linarith
  have hev2 : ∀ᶠ n : ℕ in atTop,
      (2 * (K : ℝ) * (C_grid : ℝ)) ≤ (n : ℝ) ^ (0.2 * δ) := by
    filter_upwards [eventually_log_pow_le_rpow (2 * (K : ℝ) * (C_grid : ℝ)) 0
      (by positivity : 0 < 0.2 * δ)] with n hn
    simpa using hn
  have hev3 : ∀ᶠ n : ℕ in atTop,
      (4 * (K : ℝ) * (C_grid : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    exact eventually_log_pow_le_rpow (4 * (K : ℝ) * (C_grid : ℝ)) 2 (by norm_num)
  have hev4 : ∀ᶠ n : ℕ in atTop,
      (16 * (K : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_log_pow_le_rpow (16 * (K : ℝ)) 0 (by norm_num : (0 : ℝ) < 1 / 4)] with n hn
    simpa using hn
  have hev_all : ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧
      1 / (Real.log (n : ℝ)) ^ 2 ≤ δ / 10 ∧
      2 * (K : ℝ) * (C_grid : ℝ) ≤ (n : ℝ) ^ (0.2 * δ) ∧
      4 * (K : ℝ) * (C_grid : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧
      16 * (K : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop 3, hev1, hev2, hev3, hev4] with n h3 h1 h2 h3' h4
    exact ⟨h3, h1, h2, h3', h4⟩
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₀, hN₀⟩ := hev_all
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hn3, hlog_small, hbulk_const, hnear_log, hnear_const⟩ := hN₀ n hn
  exact upper_bound_fixed_n hδ0 hδ1 hn3 hK3 hC1 rfl hfactor hlog_small hbulk_const hnear_log hnear_const

end MainUpperBound

end RandomPoly
