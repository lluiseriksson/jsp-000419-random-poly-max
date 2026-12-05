import RandomPoly.UpperBound

open scoped BigOperators Classical
open Real Complex Finset Filter

namespace RandomPoly

/-!
# Truncated Discrete Riesz Product Lower Bound

Proves the sharp polynomial-decay lower tail bound for the maximum modulus on the
unit circle of a random ±1 polynomial of length `n`, using a purely finite
truncated discrete Riesz product (zero 2D CLT, zero Lebesgue integration):
for every `0 < δ ≤ 1 / 4`, eventually
`P(max_{|z|=1} |f_n(z)| < (1 - 2 δ) √(n log n)) ≤ n ^ (-(δ^2 / 8))`.
-/

section RieszProduct

/-- Real part of `polyFin n ε (exp (i θ))`: `∑_{k=0}^{n-1} ε_k cos(k θ)`. -/
noncomputable def realSum (n : ℕ) (θ : ℝ) (ε : Signs n) : ℝ :=
  ∑ k : Fin n, sign (ε k) * Real.cos ((k : ℝ) * θ)

/-- Discrete Riesz product weight `∏_{k=0}^{n-1} (1 + a ε_k cos(k θ))`. -/
noncomputable def rieszW (n : ℕ) (a θ : ℝ) (ε : Signs n) : ℝ :=
  ∏ k : Fin n, (1 + a * sign (ε k) * Real.cos ((k : ℝ) * θ))

/-- Truncated Riesz weight supported on `L_minus ≤ realSum n θ ε ≤ L_plus`. -/
noncomputable def truncW (n : ℕ) (a L_minus L_plus θ : ℝ) (ε : Signs n) : ℝ :=
  if L_minus ≤ realSum n θ ε ∧ realSum n θ ε ≤ L_plus then rieszW n a θ ε else 0

/-- Uniform grid of `M` points inside `[π / 6, 5 π / 6]`. -/
noncomputable def gridTheta (M : ℕ) (j : Fin M) : ℝ :=
  Real.pi / 6 + (2 * Real.pi / 3) * (j : ℝ) / (M : ℝ)

lemma realSum_le_supModFin {n : ℕ} (θ : ℝ) (ε : Signs n) :
    realSum n θ ε ≤ supModFin n ε := by
  have hre : (polyFin n ε (Complex.exp ((θ : ℂ) * Complex.I))).re = realSum n θ ε := by
    have h := polyFin_re_eq_sum_cos n ε θ 0
    simpa [realSum] using h
  calc realSum n θ ε = (polyFin n ε (Complex.exp ((θ : ℂ) * Complex.I))).re := hre.symm
    _ ≤ ‖polyFin n ε (Complex.exp ((θ : ℂ) * Complex.I))‖ := Complex.re_le_norm _
    _ ≤ supModFin n ε := norm_polyFin_le_supModFin ε (Complex.norm_exp_ofReal_mul_I θ)

lemma rieszW_nonneg {n : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (θ : ℝ) (ε : Signs n) :
    0 ≤ rieszW n a θ ε := by
  unfold rieszW
  refine Finset.prod_nonneg fun k _ => ?_
  have habs : |a * sign (ε k) * Real.cos ((k : ℝ) * θ)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_sign, mul_one]
    calc a * |Real.cos ((k : ℝ) * θ)| ≤ 1 * 1 :=
          mul_le_mul ha1 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  linarith [(abs_le.mp habs).1]

lemma truncW_nonneg {n : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (L_minus L_plus θ : ℝ) (ε : Signs n) :
    0 ≤ truncW n a L_minus L_plus θ ε := by
  unfold truncW
  split_ifs
  · exact rieszW_nonneg ha0 ha1 θ ε
  · exact le_refl 0

lemma truncW_le_rieszW {n : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (L_minus L_plus θ : ℝ) (ε : Signs n) :
    truncW n a L_minus L_plus θ ε ≤ rieszW n a θ ε := by
  unfold truncW
  split_ifs
  · exact le_refl _
  · exact rieszW_nonneg ha0 ha1 θ ε

/-- Exact first moment of the Riesz product: `E[W(θ)] = 1`. -/
lemma E_fin_rieszW (n : ℕ) (a θ : ℝ) : E_fin n (rieszW n a θ) = 1 := by
  unfold rieszW
  rw [E_fin_prod (fun k b => 1 + a * sign b * Real.cos ((k : ℝ) * θ))]
  have h1 : ∀ k : Fin n, ((1 + a * sign true * Real.cos ((k : ℝ) * θ)) +
      (1 + a * sign false * Real.cos ((k : ℝ) * θ))) / 2 = 1 := by
    intro k; simp [sign]; ring
  simp_rw [h1]
  simp

/-- Exact tilted moment of the Riesz product:
`E[W(θ) exp(b * realSum(θ))] = ∏_k (cosh(b c_k) + a c_k sinh(b c_k))`. -/
lemma E_fin_rieszW_mul_exp (n : ℕ) (a b θ : ℝ) :
    E_fin n (fun ε => rieszW n a θ ε * Real.exp (b * realSum n θ ε)) =
      ∏ k : Fin n, (Real.cosh (b * Real.cos ((k : ℝ) * θ)) +
        a * Real.cos ((k : ℝ) * θ) * Real.sinh (b * Real.cos ((k : ℝ) * θ))) := by
  have hrew : ∀ ε : Signs n, rieszW n a θ ε * Real.exp (b * realSum n θ ε) =
      ∏ k : Fin n, ((1 + a * sign (ε k) * Real.cos ((k : ℝ) * θ)) *
        Real.exp (b * (sign (ε k) * Real.cos ((k : ℝ) * θ)))) := by
    intro ε
    unfold rieszW realSum
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [hrew]
  rw [E_fin_prod (fun k s => (1 + a * sign s * Real.cos ((k : ℝ) * θ)) *
      Real.exp (b * (sign s * Real.cos ((k : ℝ) * θ))))]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [sign_true, sign_false, one_mul, mul_one, neg_one_mul, mul_neg,
    Real.cosh_eq, Real.sinh_eq]
  ring

/-- Upper bound on the positively tilted Riesz moment (`a ≥ 0`, `b ≥ 0`). -/
lemma E_fin_rieszW_mul_exp_pos_le {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (θ : ℝ) :
    E_fin n (fun ε => rieszW n a θ ε * Real.exp (b * realSum n θ ε)) ≤
      Real.exp ((b ^ 2 / 2 + a * b) * ∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) := by
  rw [E_fin_rieszW_mul_exp]
  have hfac : ∀ k : Fin n,
      0 ≤ Real.cosh (b * Real.cos ((k : ℝ) * θ)) +
        a * Real.cos ((k : ℝ) * θ) * Real.sinh (b * Real.cos ((k : ℝ) * θ)) ∧
      Real.cosh (b * Real.cos ((k : ℝ) * θ)) +
        a * Real.cos ((k : ℝ) * θ) * Real.sinh (b * Real.cos ((k : ℝ) * θ)) ≤
        Real.exp ((b ^ 2 / 2 + a * b) * (Real.cos ((k : ℝ) * θ)) ^ 2) := by
    intro k
    set c : ℝ := Real.cos ((k : ℝ) * θ)
    have heq_cosh : Real.cosh (b * c) = Real.cosh (b * |c|) := by
      rcases le_total 0 c with hc | hc
      · rw [abs_of_nonneg hc]
      · rw [abs_of_nonpos hc, mul_neg, Real.cosh_neg]
    have heq_sinh : c * Real.sinh (b * c) = |c| * Real.sinh (b * |c|) := by
      rcases le_total 0 c with hc | hc
      · rw [abs_of_nonneg hc]
      · rw [abs_of_nonpos hc, mul_neg, Real.sinh_neg]; ring
    have hrew : Real.cosh (b * c) + a * c * Real.sinh (b * c) =
        Real.cosh (b * |c|) + (a * |c|) * Real.sinh (b * |c|) := by
      rw [heq_cosh, mul_assoc, heq_sinh, mul_assoc]
    rw [hrew]
    constructor
    · have h1 : 0 ≤ Real.cosh (b * |c|) := (Real.cosh_pos _).le
      have h2 : 0 ≤ (a * |c|) * Real.sinh (b * |c|) :=
        mul_nonneg (by positivity) (sinh_nonneg_of_nonneg (by positivity))
      linarith
    · have hbound := cosh_add_mul_sinh_le (u := a * |c|) (v := b * |c|) (by positivity) (by positivity)
      have hexp : (b * |c|) ^ 2 / 2 + a * |c| * (b * |c|) = (b ^ 2 / 2 + a * b) * c ^ 2 := by
        have h1 : (b * |c|) ^ 2 = b ^ 2 * c ^ 2 := by rw [mul_pow, sq_abs]
        have h2 : a * |c| * (b * |c|) = a * b * c ^ 2 := by
          calc a * |c| * (b * |c|) = a * b * |c| ^ 2 := by ring
            _ = a * b * c ^ 2 := by rw [sq_abs]
        rw [h1, h2]; ring
      rwa [hexp] at hbound
  calc ∏ k : Fin n, (Real.cosh (b * Real.cos ((k : ℝ) * θ)) +
          a * Real.cos ((k : ℝ) * θ) * Real.sinh (b * Real.cos ((k : ℝ) * θ)))
      ≤ ∏ k : Fin n, Real.exp ((b ^ 2 / 2 + a * b) * (Real.cos ((k : ℝ) * θ)) ^ 2) :=
        Finset.prod_le_prod (fun k _ => (hfac k).1) (fun k _ => (hfac k).2)
    _ = Real.exp (∑ k : Fin n, (b ^ 2 / 2 + a * b) * (Real.cos ((k : ℝ) * θ)) ^ 2) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp ((b ^ 2 / 2 + a * b) * ∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) := by
        rw [Finset.mul_sum]

/-- Upper bound on the negatively tilted Riesz moment (`0 ≤ a ≤ 1`, `b ≥ 0`). -/
lemma E_fin_rieszW_mul_exp_neg_le {n : ℕ} {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (θ : ℝ) :
    E_fin n (fun ε => rieszW n a θ ε * Real.exp (-(b * realSum n θ ε))) ≤
      Real.exp ((b ^ 2 / 2 - a * b) * (∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) +
        (n : ℝ) * (a * b ^ 3 / 2)) := by
  have hrew0 : (fun ε => rieszW n a θ ε * Real.exp (-(b * realSum n θ ε))) =
      (fun ε => rieszW n a θ ε * Real.exp ((-b) * realSum n θ ε)) := by
    ext ε; ring_nf
  rw [hrew0, E_fin_rieszW_mul_exp]
  have hfac : ∀ k : Fin n,
      0 ≤ Real.cosh ((-b) * Real.cos ((k : ℝ) * θ)) +
        a * Real.cos ((k : ℝ) * θ) * Real.sinh ((-b) * Real.cos ((k : ℝ) * θ)) ∧
      Real.cosh ((-b) * Real.cos ((k : ℝ) * θ)) +
        a * Real.cos ((k : ℝ) * θ) * Real.sinh ((-b) * Real.cos ((k : ℝ) * θ)) ≤
        Real.exp ((b ^ 2 / 2 - a * b) * (Real.cos ((k : ℝ) * θ)) ^ 2 + a * b ^ 3 / 2) := by
    intro k
    set c : ℝ := Real.cos ((k : ℝ) * θ)
    have hc1 : |c| ≤ 1 := Real.abs_cos_le_one _
    have heq_cosh : Real.cosh ((-b) * c) = Real.cosh (b * |c|) := by
      rw [neg_mul, Real.cosh_neg]
      rcases le_total 0 c with hc | hc
      · rw [abs_of_nonneg hc]
      · rw [abs_of_nonpos hc, mul_neg, Real.cosh_neg]
    have heq_sinh : c * Real.sinh ((-b) * c) = -(|c| * Real.sinh (b * |c|)) := by
      rw [neg_mul, Real.sinh_neg, mul_neg]
      congr 1
      rcases le_total 0 c with hc | hc
      · rw [abs_of_nonneg hc]
      · rw [abs_of_nonpos hc, mul_neg, Real.sinh_neg]; ring
    have hrew : Real.cosh ((-b) * c) + a * c * Real.sinh ((-b) * c) =
        Real.cosh (b * |c|) - (a * |c|) * Real.sinh (b * |c|) := by
      rw [heq_cosh, mul_assoc, heq_sinh]; ring
    rw [hrew]
    constructor
    · have ha_c : a * |c| ≤ 1 := by
        calc a * |c| ≤ 1 * 1 := mul_le_mul ha1 hc1 (abs_nonneg c) zero_le_one
          _ = 1 := one_mul 1
      have hsc : Real.sinh (b * |c|) ≤ Real.cosh (b * |c|) := by
        rw [Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-(b * |c|))]
      have hprod : (a * |c|) * Real.sinh (b * |c|) ≤ 1 * Real.cosh (b * |c|) :=
        mul_le_mul ha_c hsc (sinh_nonneg_of_nonneg (by positivity)) zero_le_one
      linarith
    · have hbound := cosh_sub_mul_sinh_le (u := a * |c|) (v := b * |c|) (by positivity) (by positivity)
      have hexp_le : (b * |c|) ^ 2 / 2 - a * |c| * (b * |c|) + a * |c| * (b * |c|) ^ 3 / 2 ≤
          (b ^ 2 / 2 - a * b) * c ^ 2 + a * b ^ 3 / 2 := by
        have h1 : (b * |c|) ^ 2 = b ^ 2 * c ^ 2 := by rw [mul_pow, sq_abs]
        have h2 : a * |c| * (b * |c|) = a * b * c ^ 2 := by
          calc a * |c| * (b * |c|) = a * b * |c| ^ 2 := by ring
            _ = a * b * c ^ 2 := by rw [sq_abs]
        have hc4 : |c| ^ 4 ≤ 1 := by
          calc |c| ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (abs_nonneg c) hc1 4
            _ = 1 := one_pow 4
        have hcub : a * |c| * (b * |c|) ^ 3 / 2 = (a * b ^ 3 / 2) * |c| ^ 4 := by ring
        have hcub_le : (a * b ^ 3 / 2) * |c| ^ 4 ≤ a * b ^ 3 / 2 := by
          calc (a * b ^ 3 / 2) * |c| ^ 4 ≤ (a * b ^ 3 / 2) * 1 :=
                mul_le_mul_of_nonneg_left hc4 (by positivity)
            _ = a * b ^ 3 / 2 := mul_one _
        rw [h1, h2, hcub]
        linarith
      exact hbound.trans (Real.exp_le_exp.mpr hexp_le)
  calc ∏ k : Fin n, (Real.cosh ((-b) * Real.cos ((k : ℝ) * θ)) +
          a * Real.cos ((k : ℝ) * θ) * Real.sinh ((-b) * Real.cos ((k : ℝ) * θ)))
      ≤ ∏ k : Fin n, Real.exp ((b ^ 2 / 2 - a * b) * (Real.cos ((k : ℝ) * θ)) ^ 2 + a * b ^ 3 / 2) :=
        Finset.prod_le_prod (fun k _ => (hfac k).1) (fun k _ => (hfac k).2)
    _ = Real.exp (∑ k : Fin n, ((b ^ 2 / 2 - a * b) * (Real.cos ((k : ℝ) * θ)) ^ 2 + a * b ^ 3 / 2)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp ((b ^ 2 / 2 - a * b) * (∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) +
          (n : ℝ) * (a * b ^ 3 / 2)) := by
        congr 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]

/-- Exact cross-correlation of two Riesz products:
`E[W(θ₁) W(θ₂)] = ∏_k (1 + a^2 cos(k θ₁) cos(k θ₂))`. -/
lemma E_fin_rieszW_mul (n : ℕ) (a θ₁ θ₂ : ℝ) :
    E_fin n (fun ε => rieszW n a θ₁ ε * rieszW n a θ₂ ε) =
      ∏ k : Fin n, (1 + a ^ 2 * Real.cos ((k : ℝ) * θ₁) * Real.cos ((k : ℝ) * θ₂)) := by
  have hrew : ∀ ε : Signs n, rieszW n a θ₁ ε * rieszW n a θ₂ ε =
      ∏ k : Fin n, ((1 + a * sign (ε k) * Real.cos ((k : ℝ) * θ₁)) *
        (1 + a * sign (ε k) * Real.cos ((k : ℝ) * θ₂))) := by
    intro ε; unfold rieszW; rw [← Finset.prod_mul_distrib]
  simp_rw [hrew]
  rw [E_fin_prod (fun k s => (1 + a * sign s * Real.cos ((k : ℝ) * θ₁)) *
      (1 + a * sign s * Real.cos ((k : ℝ) * θ₂)))]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [sign_true, sign_false]
  ring

/-- Pointwise upper bound on `rieszW` when `0 ≤ a ≤ 1/2`:
`W(θ) ≤ exp(a * realSum(θ) - (a^2 / 2) * ∑ cos^2(kθ) + n * a^3)`. -/
lemma rieszW_le_exp_cubic {n : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha12 : a ≤ 1 / 2)
    (θ : ℝ) (ε : Signs n) :
    rieszW n a θ ε ≤
      Real.exp (a * realSum n θ ε -
        (a ^ 2 / 2) * (∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) +
        (n : ℝ) * a ^ 3) := by
  unfold rieszW
  have hfac : ∀ k : Fin n,
      0 ≤ 1 + a * sign (ε k) * Real.cos ((k : ℝ) * θ) ∧
      1 + a * sign (ε k) * Real.cos ((k : ℝ) * θ) ≤
        Real.exp (a * (sign (ε k) * Real.cos ((k : ℝ) * θ)) -
          (a ^ 2 / 2) * (Real.cos ((k : ℝ) * θ)) ^ 2 + a ^ 3) := by
    intro k
    set x : ℝ := a * sign (ε k) * Real.cos ((k : ℝ) * θ)
    have habs : |x| ≤ a := by
      dsimp only [x]
      rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_sign, mul_one]
      calc a * |Real.cos ((k : ℝ) * θ)| ≤ a * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) ha0
        _ = a := mul_one a
    have hx12 : |x| ≤ 1 / 2 := habs.trans ha12
    constructor
    · linarith [(abs_le.mp hx12).1]
    · have h1 := one_add_le_exp_cubic hx12
      have hxsq : x ^ 2 = a ^ 2 * (Real.cos ((k : ℝ) * θ)) ^ 2 := by
        dsimp only [x]
        rw [mul_pow, mul_pow, sign_sq, mul_one]
      have hxcub : |x| ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (abs_nonneg x) habs 3
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      rw [hxsq]
      dsimp only [x]
      linarith
  calc ∏ k : Fin n, (1 + a * sign (ε k) * Real.cos ((k : ℝ) * θ))
      ≤ ∏ k : Fin n, Real.exp (a * (sign (ε k) * Real.cos ((k : ℝ) * θ)) -
          (a ^ 2 / 2) * (Real.cos ((k : ℝ) * θ)) ^ 2 + a ^ 3) :=
        Finset.prod_le_prod (fun k _ => (hfac k).1) (fun k _ => (hfac k).2)
    _ = Real.exp (∑ k : Fin n, (a * (sign (ε k) * Real.cos ((k : ℝ) * θ)) -
          (a ^ 2 / 2) * (Real.cos ((k : ℝ) * θ)) ^ 2 + a ^ 3)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (a * realSum n θ ε -
          (a ^ 2 / 2) * (∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) +
          (n : ℝ) * a ^ 3) := by
        congr 1
        unfold realSum
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Elementary linear upper bound on `exp` on `[0, 1]`: `exp x ≤ 1 + 2 * x`. -/
lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have he : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  nlinarith

/-- Sine lower bound on `[π / 6, 5 π / 6]`: `1 / 2 ≤ sin x`. -/
lemma half_le_sin_of_mem_Icc {x : ℝ} (hx0 : Real.pi / 6 ≤ x) (hx1 : x ≤ 5 * Real.pi / 6) :
    1 / 2 ≤ Real.sin x := by
  rcases le_total x (Real.pi / 2) with hle | hge
  · have hmono : Real.sin (Real.pi / 6) ≤ Real.sin x :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hle⟩ hx0
    simpa [Real.sin_pi_div_six] using hmono
  · have hpi_sub : Real.sin x = Real.sin (Real.pi - x) := (Real.sin_pi_sub x).symm
    rw [hpi_sub]
    have hmono : Real.sin (Real.pi / 6) ≤ Real.sin (Real.pi - x) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
    simpa [Real.sin_pi_div_six] using hmono

lemma gridTheta_mem_Icc {M : ℕ} (hM : 1 ≤ M) (j : Fin M) :
    Real.pi / 6 ≤ gridTheta M j ∧ gridTheta M j ≤ 5 * Real.pi / 6 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hj_le : (j : ℝ) ≤ (M : ℝ) := (Nat.cast_lt.mpr j.isLt).le
  unfold gridTheta
  constructor
  · have : 0 ≤ (2 * Real.pi / 3) * (j : ℝ) / (M : ℝ) := by positivity
    linarith
  · have h1 : (2 * Real.pi / 3) * (j : ℝ) / (M : ℝ) ≤ 2 * Real.pi / 3 := by
      rw [div_le_iff₀ hMpos]
      nlinarith [Real.pi_pos]
    linarith

/-- Variance estimate on the grid `[π/6, 5π/6]`:
`|∑ cos^2(k θ_j) - n / 2| ≤ 1`. -/
lemma gridTheta_cos_sq_bounds (n : ℕ) {M : ℕ} (hM : 1 ≤ M) (j : Fin M) :
    (n : ℝ) / 2 - 1 ≤ ∑ k : Fin n, (Real.cos ((k : ℝ) * gridTheta M j)) ^ 2 ∧
    ∑ k : Fin n, (Real.cos ((k : ℝ) * gridTheta M j)) ^ 2 ≤ (n : ℝ) / 2 + 1 := by
  obtain ⟨h0, h1⟩ := gridTheta_mem_Icc hM j
  have hsin : 1 / 2 ≤ Real.sin (gridTheta M j) := half_le_sin_of_mem_Icc h0 h1
  have hsin_ne : Real.sin (gridTheta M j) ≠ 0 := by linarith
  have hdir := abs_sum_cos_sq_sub_half_le n (gridTheta M j) 0 hsin_ne
  simp only [sub_zero] at hdir
  rw [abs_of_pos (by linarith : 0 < Real.sin (gridTheta M j))] at hdir
  have hbound : 1 / (2 * Real.sin (gridTheta M j)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hsum_eq : ∑ k : Fin n, (Real.cos ((k : ℝ) * gridTheta M j)) ^ 2 =
      ∑ k ∈ Finset.range n, (Real.cos ((k : ℝ) * gridTheta M j)) ^ 2 :=
    (Finset.sum_range (fun k : ℕ => (Real.cos ((k : ℝ) * gridTheta M j)) ^ 2)).symm
  rw [hsum_eq]
  have habs := abs_le.mp (hdir.trans hbound)
  constructor <;> linarith

/-- Cross-term cosine bound for distinct grid points `j ≠ l`:
`∑_{k=0}^{n-1} cos(k θ_j) cos(k θ_l) ≤ 3 M / 4 + 1`. -/
lemma gridTheta_cross_sum_le (n : ℕ) {M : ℕ} (hM : 1 ≤ M) {j l : Fin M} (hjl : j ≠ l) :
    ∑ k : Fin n, Real.cos ((k : ℝ) * gridTheta M j) * Real.cos ((k : ℝ) * gridTheta M l) ≤
      3 * (M : ℝ) / 4 + 1 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hprod_id : ∀ k : Fin n,
      Real.cos ((k : ℝ) * gridTheta M j) * Real.cos ((k : ℝ) * gridTheta M l) =
      (1 / 2) * Real.cos ((k : ℝ) * (gridTheta M j - gridTheta M l) + 0) +
      (1 / 2) * Real.cos ((k : ℝ) * (gridTheta M j + gridTheta M l) + 0) := by
    intro k
    have h1 := Real.cos_sub ((k : ℝ) * gridTheta M j) ((k : ℝ) * gridTheta M l)
    have h2 := Real.cos_add ((k : ℝ) * gridTheta M j) ((k : ℝ) * gridTheta M l)
    have ha : (k : ℝ) * gridTheta M j - (k : ℝ) * gridTheta M l =
        (k : ℝ) * (gridTheta M j - gridTheta M l) + 0 := by ring
    have hb : (k : ℝ) * gridTheta M j + (k : ℝ) * gridTheta M l =
        (k : ℝ) * (gridTheta M j + gridTheta M l) + 0 := by ring
    rw [ha] at h1; rw [hb] at h2
    linarith
  simp_rw [hprod_id]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_range (fun k : ℕ => Real.cos ((k : ℝ) * (gridTheta M j - gridTheta M l) + 0)),
    ← Finset.sum_range (fun k : ℕ => Real.cos ((k : ℝ) * (gridTheta M j + gridTheta M l) + 0))]
  -- Bound the sum-angle part: (θ_j + θ_l)/2 ∈ [π/6, 5π/6]
  obtain ⟨hj0, hj1⟩ := gridTheta_mem_Icc hM j
  obtain ⟨hl0, hl1⟩ := gridTheta_mem_Icc hM l
  have hsin_sum : 1 / 2 ≤ Real.sin ((gridTheta M j + gridTheta M l) / 2) :=
    half_le_sin_of_mem_Icc (by linarith) (by linarith)
  have hsum_dir := abs_sum_cos_le n (gridTheta M j + gridTheta M l) 0 (by linarith)
  have hsum_le : ∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * (gridTheta M j + gridTheta M l) + 0) ≤ 2 := by
    calc _ ≤ |∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * (gridTheta M j + gridTheta M l) + 0)| :=
          le_abs_self _
      _ ≤ 1 / |Real.sin ((gridTheta M j + gridTheta M l) / 2)| := hsum_dir
      _ = 1 / Real.sin ((gridTheta M j + gridTheta M l) / 2) := by rw [abs_of_pos (by linarith)]
      _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  -- Bound the difference-angle part: |(θ_j - θ_l)/2| ∈ [π / (3 M), π / 3]
  set d : ℝ := |(gridTheta M j - gridTheta M l) / 2|
  have hd_ge : Real.pi / (3 * (M : ℝ)) ≤ d := by
    dsimp only [d, gridTheta]
    have hsub : (Real.pi / 6 + 2 * Real.pi / 3 * (j : ℝ) / (M : ℝ) -
        (Real.pi / 6 + 2 * Real.pi / 3 * (l : ℝ) / (M : ℝ))) / 2 =
        (Real.pi / (3 * (M : ℝ))) * ((j : ℝ) - (l : ℝ)) := by
      field_simp [hMpos.ne']; ring
    rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (3 * (M : ℝ)))]
    have hdiff_ge1 : (1 : ℝ) ≤ |(j : ℝ) - (l : ℝ)| := by
      have hne : j.val ≠ l.val := fun h => hjl (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : (j.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (l.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    calc Real.pi / (3 * (M : ℝ)) = Real.pi / (3 * (M : ℝ)) * 1 := (mul_one _).symm
      _ ≤ Real.pi / (3 * (M : ℝ)) * |(j : ℝ) - (l : ℝ)| :=
          mul_le_mul_of_nonneg_left hdiff_ge1 (by positivity)
  have hd_le : d ≤ Real.pi / 3 := by
    dsimp only [d]
    rw [abs_le]
    constructor <;> linarith
  have hsin_diff : 2 / (3 * (M : ℝ)) ≤ |Real.sin ((gridTheta M j - gridTheta M l) / 2)| := by
    have hsin_abs : |Real.sin ((gridTheta M j - gridTheta M l) / 2)| = Real.sin d := by
      dsimp only [d]
      rcases le_total 0 ((gridTheta M j - gridTheta M l) / 2) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))]
      · rw [abs_of_nonpos h0, Real.sin_neg]
        have hpos : 0 ≤ Real.sin (-((gridTheta M j - gridTheta M l) / 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at hpos
        rw [abs_of_nonpos (by linarith)]
    rw [hsin_abs]
    have hjord := two_div_pi_mul_le_sin (by positivity : 0 ≤ d) (by linarith [Real.pi_pos])
    calc 2 / (3 * (M : ℝ)) = (2 / Real.pi) * (Real.pi / (3 * (M : ℝ))) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ (2 / Real.pi) * d := mul_le_mul_of_nonneg_left hd_ge (by positivity)
      _ ≤ Real.sin d := hjord
  have hsin_diff_ne : Real.sin ((gridTheta M j - gridTheta M l) / 2) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hsin_diff
    have : (0 : ℝ) < 2 / (3 * (M : ℝ)) := by positivity
    linarith
  have hdiff_dir := abs_sum_cos_le n (gridTheta M j - gridTheta M l) 0 hsin_diff_ne
  have hdiff_le : ∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * (gridTheta M j - gridTheta M l) + 0) ≤
      3 * (M : ℝ) / 2 := by
    calc _ ≤ |∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * (gridTheta M j - gridTheta M l) + 0)| :=
          le_abs_self _
      _ ≤ 1 / |Real.sin ((gridTheta M j - gridTheta M l) / 2)| := hdiff_dir
      _ ≤ 1 / (2 / (3 * (M : ℝ))) := one_div_le_one_div_of_le (by positivity) hsin_diff
      _ = 3 * (M : ℝ) / 2 := by field_simp
  linarith

end RieszProduct

section MainLowerBound

/-- First-moment lower bound for a single truncated Riesz weight at angle `θ`:
if `|∑ cos^2(k θ) - n / 2| ≤ 1`, then `E[truncW(θ)] ≥ 1 - 2 e n^(-3 δ^2 / 16)`. -/
private lemma riesz_trunc_first_moment_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {n : ℕ} (hn3 : 3 ≤ n) (θ : ℝ)
    (hlog_le_n : 16 * Real.log (n : ℝ) ≤ (n : ℝ))
    (hcub_le : 16 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ))
    (hcos_lo : (n : ℝ) / 2 - 1 ≤ ∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2)
    (hcos_hi : ∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2 ≤ (n : ℝ) / 2 + 1) :
    1 - 2 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) ≤
      E_fin n (truncW n
        (2 * (1 - δ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
        ((1 - 2 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
        ((1 - δ / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) θ) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set a : ℝ := 2 * (1 - δ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  set L_minus : ℝ := (1 - 2 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  set L_plus : ℝ := (1 - δ / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have ha0 : 0 ≤ a :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have ha1 : a ≤ 1 := by
    have hsqrt_le : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 4 := by
      have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ (1 / 4) ^ 2 := by
        rw [div_le_iff₀ hnpos]; linarith
      calc Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
          ≤ Real.sqrt ((1 / 4) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 1 / 4 := Real.sqrt_sq (by norm_num)
    dsimp only [a]; nlinarith
  have hsq_ln : (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2 = Real.log (n : ℝ) / (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hprod_sqrt : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) *
      Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have : Real.log (n : ℝ) / (n : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) = (Real.log (n : ℝ)) ^ 2 := by
      field_simp [hnpos.ne']
    rw [this, Real.sqrt_sq hlog_pos.le]
  -- Upper tail: b₁ = (δ/2) * √(log n / n)
  set b₁ : ℝ := (δ / 2) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  have hb₁0 : 0 ≤ b₁ := by positivity
  have hup_pt : ∀ ε : Signs n,
      (if L_plus < realSum n θ ε then rieszW n a θ ε else 0) ≤
        Real.exp (-(b₁ * L_plus)) * (rieszW n a θ ε * Real.exp (b₁ * realSum n θ ε)) := by
    intro ε
    have hW0 := rieszW_nonneg ha0 ha1 θ ε
    split_ifs with hgt
    · have h1 : 1 ≤ Real.exp (b₁ * (realSum n θ ε - L_plus)) :=
        Real.one_le_exp (mul_nonneg hb₁0 (by linarith))
      have hrew : Real.exp (-(b₁ * L_plus)) * (rieszW n a θ ε * Real.exp (b₁ * realSum n θ ε)) =
          rieszW n a θ ε * Real.exp (b₁ * (realSum n θ ε - L_plus)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [hrew]
      exact le_mul_of_one_le_right hW0 h1
    · positivity
  have hup_E : E_fin n (fun ε => if L_plus < realSum n θ ε then rieszW n a θ ε else 0) ≤
      Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) := by
    have h1 : E_fin n (fun ε => if L_plus < realSum n θ ε then rieszW n a θ ε else 0) ≤
        Real.exp (-(b₁ * L_plus) + (b₁ ^ 2 / 2 + a * b₁) *
          ∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) := by
      calc E_fin n (fun ε => if L_plus < realSum n θ ε then rieszW n a θ ε else 0)
          ≤ E_fin n (fun ε => Real.exp (-(b₁ * L_plus)) *
              (rieszW n a θ ε * Real.exp (b₁ * realSum n θ ε))) := E_fin_mono hup_pt
        _ = Real.exp (-(b₁ * L_plus)) *
              E_fin n (fun ε => rieszW n a θ ε * Real.exp (b₁ * realSum n θ ε)) :=
            E_fin_mul_const _ _
        _ ≤ Real.exp (-(b₁ * L_plus)) *
              Real.exp ((b₁ ^ 2 / 2 + a * b₁) * ∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (E_fin_rieszW_mul_exp_pos_le ha0 hb₁0 θ) (Real.exp_pos _).le
        _ = Real.exp (-(b₁ * L_plus) + (b₁ ^ 2 / 2 + a * b₁) *
              ∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) := (Real.exp_add _ _).symm
    have hb₁L : b₁ * L_plus = (δ / 2) * (1 - δ / 2) * Real.log (n : ℝ) := by
      dsimp only [b₁, L_plus]
      calc _ = (δ / 2) * (1 - δ / 2) *
            (Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by ring
        _ = _ := by rw [hprod_sqrt]
    have hcoef_eq : b₁ ^ 2 / 2 + a * b₁ =
        (δ ^ 2 / 8 + (1 - δ) * δ) * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [b₁, a]
      calc _ = (δ ^ 2 / 8 + (1 - δ) * δ) * (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2 := by ring
        _ = _ := by rw [hsq_ln]
    have hcoef_nn : 0 ≤ b₁ ^ 2 / 2 + a * b₁ := by positivity
    have hcoef_le1 : b₁ ^ 2 / 2 + a * b₁ ≤ 1 := by
      rw [hcoef_eq]
      have h1' : δ ^ 2 / 8 + (1 - δ) * δ ≤ 1 := by nlinarith
      have h2' : Real.log (n : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hnpos]; linarith
      have := mul_le_mul h1' h2' (by positivity) zero_le_one
      linarith
    have hexp_le : -(b₁ * L_plus) + (b₁ ^ 2 / 2 + a * b₁) *
        ∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2 ≤
        1 + (-(3 * δ ^ 2 / 16)) * Real.log (n : ℝ) := by
      have hmul_cos : (b₁ ^ 2 / 2 + a * b₁) * ∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2 ≤
          (b₁ ^ 2 / 2 + a * b₁) * ((n : ℝ) / 2) + (b₁ ^ 2 / 2 + a * b₁) * 1 := by
        have := mul_le_mul_of_nonneg_left hcos_hi hcoef_nn
        linarith
      have hmain : (b₁ ^ 2 / 2 + a * b₁) * ((n : ℝ) / 2) =
          (δ ^ 2 / 16 + (1 - δ) * δ / 2) * Real.log (n : ℝ) := by
        rw [hcoef_eq]; field_simp [hnpos.ne']; ring
      rw [hmain] at hmul_cos
      rw [hb₁L]
      linarith
    calc _ ≤ Real.exp (-(b₁ * L_plus) + (b₁ ^ 2 / 2 + a * b₁) *
            ∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) := h1
      _ ≤ Real.exp (1 + (-(3 * δ ^ 2 / 16)) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hnpos, mul_comm (Real.log (n : ℝ))]
  -- Lower tail: b₂ = δ * √(log n / n)
  set b₂ : ℝ := δ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  have hb₂0 : 0 ≤ b₂ := by positivity
  have hlo_pt : ∀ ε : Signs n,
      (if realSum n θ ε < L_minus then rieszW n a θ ε else 0) ≤
        Real.exp (b₂ * L_minus) * (rieszW n a θ ε * Real.exp (-(b₂ * realSum n θ ε))) := by
    intro ε
    have hW0 := rieszW_nonneg ha0 ha1 θ ε
    split_ifs with hlt
    · have h1 : 1 ≤ Real.exp (b₂ * (L_minus - realSum n θ ε)) :=
        Real.one_le_exp (mul_nonneg hb₂0 (by linarith))
      have hrew : Real.exp (b₂ * L_minus) * (rieszW n a θ ε * Real.exp (-(b₂ * realSum n θ ε))) =
          rieszW n a θ ε * Real.exp (b₂ * (L_minus - realSum n θ ε)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [hrew]
      exact le_mul_of_one_le_right hW0 h1
    · positivity
  have hlo_E : E_fin n (fun ε => if realSum n θ ε < L_minus then rieszW n a θ ε else 0) ≤
      Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) := by
    have h1 : E_fin n (fun ε => if realSum n θ ε < L_minus then rieszW n a θ ε else 0) ≤
        Real.exp (b₂ * L_minus + ((b₂ ^ 2 / 2 - a * b₂) *
          (∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) + (n : ℝ) * (a * b₂ ^ 3 / 2))) := by
      calc E_fin n (fun ε => if realSum n θ ε < L_minus then rieszW n a θ ε else 0)
          ≤ E_fin n (fun ε => Real.exp (b₂ * L_minus) *
              (rieszW n a θ ε * Real.exp (-(b₂ * realSum n θ ε)))) := E_fin_mono hlo_pt
        _ = Real.exp (b₂ * L_minus) *
              E_fin n (fun ε => rieszW n a θ ε * Real.exp (-(b₂ * realSum n θ ε))) :=
            E_fin_mul_const _ _
        _ ≤ Real.exp (b₂ * L_minus) *
              Real.exp ((b₂ ^ 2 / 2 - a * b₂) *
                (∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) + (n : ℝ) * (a * b₂ ^ 3 / 2)) :=
            mul_le_mul_of_nonneg_left (E_fin_rieszW_mul_exp_neg_le ha0 ha1 hb₂0 θ) (Real.exp_pos _).le
        _ = Real.exp (b₂ * L_minus + ((b₂ ^ 2 / 2 - a * b₂) *
              (∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) + (n : ℝ) * (a * b₂ ^ 3 / 2))) :=
            (Real.exp_add _ _).symm
    have hb₂L : b₂ * L_minus = δ * (1 - 2 * δ) * Real.log (n : ℝ) := by
      dsimp only [b₂, L_minus]
      calc _ = δ * (1 - 2 * δ) *
            (Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by ring
        _ = _ := by rw [hprod_sqrt]
    have hcoef_eq : b₂ ^ 2 / 2 - a * b₂ =
        (δ ^ 2 / 2 - 2 * (1 - δ) * δ) * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [b₂, a]
      calc _ = (δ ^ 2 / 2 - 2 * (1 - δ) * δ) * (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2 := by ring
        _ = _ := by rw [hsq_ln]
    have hcoef_neg : b₂ ^ 2 / 2 - a * b₂ ≤ 0 := by
      rw [hcoef_eq]
      have h1' : δ ^ 2 / 2 - 2 * (1 - δ) * δ ≤ 0 := by
        have hid : δ ^ 2 / 2 - 2 * (1 - δ) * δ = δ * (5 * δ / 2 - 2) := by ring
        rw [hid]
        exact mul_nonpos_of_nonneg_of_nonpos hδ0.le (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg h1' (by positivity)
    have hcoef_err : -(b₂ ^ 2 / 2 - a * b₂) ≤ 1 / 2 := by
      rw [hcoef_eq]
      have h1' : -(δ ^ 2 / 2 - 2 * (1 - δ) * δ) ≤ 2 := by
        have hid : -(δ ^ 2 / 2 - 2 * (1 - δ) * δ) = 2 * δ - 5 / 2 * δ ^ 2 := by ring
        linarith [sq_nonneg δ]
      have h2' : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 16 := by rw [div_le_iff₀ hnpos]; linarith
      have hprod := mul_le_mul h1' h2' (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hcub_err : (n : ℝ) * (a * b₂ ^ 3 / 2) ≤ 1 / 2 := by
      have ha_le : a ≤ 2 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [a]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have hb₂_le : b₂ ≤ Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [b₂]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith)
      have hpow4 : a * b₂ ^ 3 ≤ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
        have hb3 : b₂ ^ 3 ≤ (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 3 :=
          pow_le_pow_left₀ hb₂0 hb₂_le 3
        have h4 : (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) *
            (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 3 = (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
          calc _ = ((Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2) ^ 2 := by ring
            _ = _ := by rw [hsq_ln]
        calc a * b₂ ^ 3 ≤ (2 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) *
              (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 3 :=
              mul_le_mul ha_le hb3 (by positivity) (by positivity)
          _ = 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by linarith
      have hsq_le : (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
        field_simp [hnpos.ne']
      have hdiv_le : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ 1 / 2 := by
        have hn_half : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
          calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        rw [div_le_iff₀ hnpos]
        linarith
      have hstep1 : (n : ℝ) * (a * b₂ ^ 3) ≤ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
        calc (n : ℝ) * (a * b₂ ^ 3) ≤ (n : ℝ) * (2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hpow4 hnpos.le
          _ = 2 * ((n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) := by ring
          _ = 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by rw [hsq_le]
      linarith
    have hexp_le : b₂ * L_minus + ((b₂ ^ 2 / 2 - a * b₂) *
        (∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) + (n : ℝ) * (a * b₂ ^ 3 / 2)) ≤
        1 + (-(3 * δ ^ 2 / 16)) * Real.log (n : ℝ) := by
      have hmul_cos : (b₂ ^ 2 / 2 - a * b₂) * ∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2 ≤
          (b₂ ^ 2 / 2 - a * b₂) * ((n : ℝ) / 2 - 1) :=
        mul_le_mul_of_nonpos_left hcos_lo hcoef_neg
      have hmain : (b₂ ^ 2 / 2 - a * b₂) * ((n : ℝ) / 2) =
          (δ ^ 2 / 4 - (1 - δ) * δ) * Real.log (n : ℝ) := by
        rw [hcoef_eq]; field_simp [hnpos.ne']; ring
      have hmain_comb : b₂ * L_minus + (b₂ ^ 2 / 2 - a * b₂) * ((n : ℝ) / 2) =
          (-(3 * δ ^ 2 / 4)) * Real.log (n : ℝ) := by
        rw [hb₂L, hmain]; ring
      have hmono_exp : (-(3 * δ ^ 2 / 4)) * Real.log (n : ℝ) ≤
          (-(3 * δ ^ 2 / 16)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg δ]) hlog_pos.le
      have hmul_expand : (b₂ ^ 2 / 2 - a * b₂) * ((n : ℝ) / 2 - 1) =
          (b₂ ^ 2 / 2 - a * b₂) * ((n : ℝ) / 2) + (-(b₂ ^ 2 / 2 - a * b₂)) := by ring
      linarith only [hmul_cos, hmul_expand, hmain_comb, hmono_exp, hcoef_err, hcub_err]
    calc _ ≤ Real.exp (b₂ * L_minus + ((b₂ ^ 2 / 2 - a * b₂) *
            (∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) + (n : ℝ) * (a * b₂ ^ 3 / 2))) := h1
      _ ≤ Real.exp (1 + (-(3 * δ ^ 2 / 16)) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hnpos, mul_comm (Real.log (n : ℝ))]
  -- Combine: W ≤ truncW + W * 1_{> L_plus} + W * 1_{< L_minus}
  have hsplit : ∀ ε : Signs n,
      rieszW n a θ ε ≤ truncW n a L_minus L_plus θ ε +
        ((if L_plus < realSum n θ ε then rieszW n a θ ε else 0) +
         (if realSum n θ ε < L_minus then rieszW n a θ ε else 0)) := by
    intro ε
    have hW0 := rieszW_nonneg ha0 ha1 θ ε
    unfold truncW
    by_cases h1 : L_minus ≤ realSum n θ ε
    · by_cases h2 : realSum n θ ε ≤ L_plus
      · rw [if_pos ⟨h1, h2⟩, if_neg (not_lt.mpr h2), if_neg (not_lt.mpr h1)]; linarith
      · rw [if_neg (fun h => h2 h.2), if_pos (not_le.mp h2), if_neg (not_lt.mpr h1)]; linarith
    · rw [if_neg (fun h => h1 h.1), if_pos (not_le.mp h1)]
      split_ifs <;> linarith
  have hE_split := E_fin_mono hsplit
  rw [E_fin_rieszW, E_fin_add, E_fin_add] at hE_split
  linarith

/-- Diagonal second-moment bound for a single truncated Riesz weight:
`E[truncW(θ)^2] ≤ e * n^(1 - δ)`. -/
private lemma riesz_trunc_diag_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {n : ℕ} (hn3 : 3 ≤ n) (θ : ℝ)
    (hlog_le_n : 16 * Real.log (n : ℝ) ≤ (n : ℝ))
    (hcub_le : 16 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ))
    (hcos_lo : (n : ℝ) / 2 - 1 ≤ ∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) :
    E_fin n (fun ε =>
      truncW n
        (2 * (1 - δ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
        ((1 - 2 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
        ((1 - δ / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) θ ε *
      truncW n
        (2 * (1 - δ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
        ((1 - 2 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
        ((1 - δ / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) θ ε) ≤
      Real.exp 1 * (n : ℝ) ^ (1 - δ) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h3 : Real.exp 1 ≤ (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
  set a : ℝ := 2 * (1 - δ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  set L_minus : ℝ := (1 - 2 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  set L_plus : ℝ := (1 - δ / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have ha0 : 0 ≤ a :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have ha12 : a ≤ 1 / 2 := by
    have hsqrt_le : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 4 := by
      have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ (1 / 4) ^ 2 := by
        rw [div_le_iff₀ hnpos]; linarith
      calc Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
          ≤ Real.sqrt ((1 / 4) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 1 / 4 := Real.sqrt_sq (by norm_num)
    dsimp only [a]; nlinarith
  have ha1 : a ≤ 1 := ha12.trans (by norm_num)
  have hpt : ∀ ε : Signs n, truncW n a L_minus L_plus θ ε ≤ Real.exp 1 * (n : ℝ) ^ (1 - δ) := by
    intro ε
    unfold truncW
    split_ifs with hcond
    · have hcub := rieszW_le_exp_cubic ha0 ha12 θ ε
      have hsq_ln : (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2 = Real.log (n : ℝ) / (n : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hprod_sqrt : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) *
          Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        have : Real.log (n : ℝ) / (n : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) = (Real.log (n : ℝ)) ^ 2 := by
          field_simp [hnpos.ne']
        rw [this, Real.sqrt_sq hlog_pos.le]
      have haL : a * L_plus = 2 * (1 - δ) * (1 - δ / 2) * Real.log (n : ℝ) := by
        dsimp only [a, L_plus]
        calc _ = 2 * (1 - δ) * (1 - δ / 2) *
              (Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by ring
          _ = _ := by rw [hprod_sqrt]
      have ha2 : a ^ 2 / 2 = 2 * (1 - δ) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [a]
        calc _ = 2 * (1 - δ) ^ 2 * (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2 := by ring
          _ = _ := by rw [hsq_ln]
      have ha2_err : a ^ 2 / 2 ≤ 1 / 2 := by
        have hsq : a ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith) ha12
        linarith
      have hna3_err : (n : ℝ) * a ^ 3 ≤ 1 / 2 := by
        have ha_le : a ≤ 2 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
          dsimp only [a]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        have hsqrt_le_log : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
          have : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
            calc Real.log (n : ℝ) = Real.log (n : ℝ) * 1 := (mul_one _).symm
              _ ≤ Real.log (n : ℝ) * Real.log (n : ℝ) :=
                  mul_le_mul_of_nonneg_left hlog_ge1 hlog_pos.le
              _ = (Real.log (n : ℝ)) ^ 2 := (sq _).symm
          calc Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt ((Real.log (n : ℝ)) ^ 2) :=
                Real.sqrt_le_sqrt this
            _ = Real.log (n : ℝ) := Real.sqrt_sq hlog_pos.le
        have hcub_a : (n : ℝ) * a ^ 3 ≤ 8 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 2 : ℝ) := by
          have hpow3 : a ^ 3 ≤ 8 * (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 3 := by
            calc a ^ 3 ≤ (2 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 3 :=
                  pow_le_pow_left₀ ha0 ha_le 3
              _ = _ := by ring
          have hsqrt3 : (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 3 =
              Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
            rw [Real.sqrt_div hlog_pos.le]
            have h1 : (Real.sqrt (Real.log (n : ℝ))) ^ 3 = Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
              rw [pow_succ, Real.sq_sqrt hlog_pos.le]
            have h2 : (Real.sqrt (n : ℝ)) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
              rw [pow_succ, Real.sq_sqrt hnpos.le]
            rw [div_pow, h1, h2]
          have hsqrt_n : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
          calc (n : ℝ) * a ^ 3
              ≤ (n : ℝ) * (8 * (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 3) :=
                mul_le_mul_of_nonneg_left hpow3 hnpos.le
            _ = 8 * (Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) / Real.sqrt (n : ℝ) := by
                rw [hsqrt3]; field_simp [hnpos.ne']
            _ ≤ 8 * (Real.log (n : ℝ) * Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by
                apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le_log hlog_pos.le) (by norm_num)
            _ = 8 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 2 : ℝ) := by
                rw [hsqrt_n, sq]
        have hdiv : 8 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        exact hcub_a.trans hdiv
      have hexp_le : a * realSum n θ ε -
          (a ^ 2 / 2) * (∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) + (n : ℝ) * a ^ 3 ≤
          1 + (1 - δ) * Real.log (n : ℝ) := by
        have h1 : a * realSum n θ ε ≤ a * L_plus := mul_le_mul_of_nonneg_left hcond.2 ha0
        have h2 : (a ^ 2 / 2) * ((n : ℝ) / 2 - 1) ≤
            (a ^ 2 / 2) * (∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcos_lo (by positivity)
        have hmain : a * L_plus - (a ^ 2 / 2) * ((n : ℝ) / 2) = (1 - δ) * Real.log (n : ℝ) := by
          rw [haL, ha2]; field_simp [hnpos.ne']; ring
        have h2' : (a ^ 2 / 2) * ((n : ℝ) / 2) - a ^ 2 / 2 ≤
            (a ^ 2 / 2) * (∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) := by linarith only [h2]
        linarith only [h1, h2', hmain, ha2_err, hna3_err]
      calc rieszW n a θ ε
          ≤ Real.exp (a * realSum n θ ε -
              (a ^ 2 / 2) * (∑ k : Fin n, (Real.cos ((k : ℝ) * θ)) ^ 2) + (n : ℝ) * a ^ 3) := hcub
        _ ≤ Real.exp (1 + (1 - δ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
        _ = Real.exp 1 * (n : ℝ) ^ (1 - δ) := by
            rw [Real.exp_add, Real.rpow_def_of_pos hnpos, mul_comm (Real.log (n : ℝ))]
    · positivity
  have h1 : ∀ ε : Signs n,
      truncW n a L_minus L_plus θ ε * truncW n a L_minus L_plus θ ε ≤
        (Real.exp 1 * (n : ℝ) ^ (1 - δ)) * rieszW n a θ ε := fun ε =>
    mul_le_mul (hpt ε) (truncW_le_rieszW ha0 ha1 L_minus L_plus _ ε)
      (truncW_nonneg ha0 ha1 L_minus L_plus _ ε) (by positivity)
  calc _ ≤ E_fin n (fun ε => (Real.exp 1 * (n : ℝ) ^ (1 - δ)) * rieszW n a θ ε) := E_fin_mono h1
    _ = Real.exp 1 * (n : ℝ) ^ (1 - δ) * E_fin n (rieszW n a θ) := E_fin_mul_const _ _
    _ = Real.exp 1 * (n : ℝ) ^ (1 - δ) := by rw [E_fin_rieszW, mul_one]

/-- Off-diagonal second-moment bound for distinct grid points `j ≠ l`:
`E[truncW(θ_j) * truncW(θ_l)] ≤ 1 + 16 * (log n) * n^(-δ/2)`. -/
private lemma riesz_trunc_offdiag_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {n M : ℕ} (hn3 : 3 ≤ n) (hM1 : 1 ≤ M)
    (hlog_le_n : 16 * Real.log (n : ℝ) ≤ (n : ℝ))
    (hM_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 - δ / 2))
    (hM_le : (M : ℝ) ≤ (n : ℝ) ^ (1 - δ / 2))
    (hoff_le : 8 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (δ / 2))
    {j l : Fin M} (hjl : j ≠ l) :
    E_fin n (fun ε =>
      truncW n
        (2 * (1 - δ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
        ((1 - 2 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
        ((1 - δ / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) (gridTheta M j) ε *
      truncW n
        (2 * (1 - δ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
        ((1 - 2 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
        ((1 - δ / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) (gridTheta M l) ε) ≤
      1 + 16 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set a : ℝ := 2 * (1 - δ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  set L_minus : ℝ := (1 - 2 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  set L_plus : ℝ := (1 - δ / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have ha0 : 0 ≤ a :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have ha1 : a ≤ 1 := by
    have hsqrt_le : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 4 := by
      have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ (1 / 4) ^ 2 := by
        rw [div_le_iff₀ hnpos]; linarith
      calc Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
          ≤ Real.sqrt ((1 / 4) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 1 / 4 := Real.sqrt_sq (by norm_num)
    dsimp only [a]; nlinarith
  have hpt : ∀ ε : Signs n,
      truncW n a L_minus L_plus (gridTheta M j) ε *
        truncW n a L_minus L_plus (gridTheta M l) ε ≤
        rieszW n a (gridTheta M j) ε * rieszW n a (gridTheta M l) ε := fun ε =>
    mul_le_mul (truncW_le_rieszW ha0 ha1 L_minus L_plus _ ε)
      (truncW_le_rieszW ha0 ha1 L_minus L_plus _ ε)
      (truncW_nonneg ha0 ha1 L_minus L_plus _ ε) (rieszW_nonneg ha0 ha1 _ ε)
  have hprod_le : E_fin n (fun ε => rieszW n a (gridTheta M j) ε * rieszW n a (gridTheta M l) ε) ≤
      Real.exp (a ^ 2 * ∑ k : Fin n,
        Real.cos ((k : ℝ) * gridTheta M j) * Real.cos ((k : ℝ) * gridTheta M l)) := by
    rw [E_fin_rieszW_mul]
    have hfac_nn : ∀ k : Fin n,
        0 ≤ 1 + a ^ 2 * Real.cos ((k : ℝ) * gridTheta M j) * Real.cos ((k : ℝ) * gridTheta M l) := by
      intro k
      have h1 : |a ^ 2 * Real.cos ((k : ℝ) * gridTheta M j) * Real.cos ((k : ℝ) * gridTheta M l)| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a)]
        have ha2_le : a ^ 2 ≤ 1 := by
          have := sq_le_sq' (by linarith) ha1
          simpa using this
        calc a ^ 2 * |Real.cos _| * |Real.cos _|
            ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul ha2_le (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one)
                (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      linarith [(abs_le.mp h1).1]
    calc ∏ k : Fin n, (1 + a ^ 2 * Real.cos ((k : ℝ) * gridTheta M j) * Real.cos ((k : ℝ) * gridTheta M l))
        ≤ ∏ k : Fin n, Real.exp (a ^ 2 * Real.cos ((k : ℝ) * gridTheta M j) * Real.cos ((k : ℝ) * gridTheta M l)) :=
          Finset.prod_le_prod (fun k _ => hfac_nn k) fun k _ => by
            linarith [Real.add_one_le_exp (a ^ 2 * Real.cos ((k : ℝ) * gridTheta M j) * Real.cos ((k : ℝ) * gridTheta M l))]
      _ = Real.exp (∑ k : Fin n, a ^ 2 * Real.cos ((k : ℝ) * gridTheta M j) * Real.cos ((k : ℝ) * gridTheta M l)) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (a ^ 2 * ∑ k : Fin n, Real.cos ((k : ℝ) * gridTheta M j) * Real.cos ((k : ℝ) * gridTheta M l)) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have ha2_le : a ^ 2 ≤ 4 * Real.log (n : ℝ) / (n : ℝ) := by
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h4_le : (2 * (1 - δ)) ^ 2 ≤ 4 := by
      have := sq_le_sq' (by linarith) (by linarith : 2 * (1 - δ) ≤ 2)
      linarith
    have hdiv_eq : 4 * Real.log (n : ℝ) / (n : ℝ) = 4 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    rw [hdiv_eq]
    exact mul_le_mul_of_nonneg_right h4_le (by positivity)
  have hcross := gridTheta_cross_sum_le n hM1 hjl
  have hM_bound : 3 * (M : ℝ) / 4 + 1 ≤ 2 * (n : ℝ) ^ (1 - δ / 2) := by
    linarith only [hM_le, hM_ge4]
  have hexp_arg_le : a ^ 2 * ∑ k : Fin n,
      Real.cos ((k : ℝ) * gridTheta M j) * Real.cos ((k : ℝ) * gridTheta M l) ≤
      8 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2)) := by
    have h1 : a ^ 2 * ∑ k : Fin n,
        Real.cos ((k : ℝ) * gridTheta M j) * Real.cos ((k : ℝ) * gridTheta M l) ≤
        (4 * Real.log (n : ℝ) / (n : ℝ)) * (2 * (n : ℝ) ^ (1 - δ / 2)) := by
      calc _ ≤ a ^ 2 * (2 * (n : ℝ) ^ (1 - δ / 2)) :=
            mul_le_mul_of_nonneg_left (hcross.trans hM_bound) (sq_nonneg a)
        _ ≤ (4 * Real.log (n : ℝ) / (n : ℝ)) * (2 * (n : ℝ) ^ (1 - δ / 2)) :=
            mul_le_mul_of_nonneg_right ha2_le (by positivity)
    have hrew : (4 * Real.log (n : ℝ) / (n : ℝ)) * (2 * (n : ℝ) ^ (1 - δ / 2)) =
        8 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2)) := by
      have hpow : (n : ℝ) ^ (1 - δ / 2) / (n : ℝ) = (n : ℝ) ^ (-(δ / 2)) := by
        conv_lhs => rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hnpos]
        congr 1; ring
      calc _ = 8 * Real.log (n : ℝ) * ((n : ℝ) ^ (1 - δ / 2) / (n : ℝ)) := by ring
        _ = _ := by rw [hpow]
    rwa [hrew] at h1
  have harg_le1 : 8 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2)) ≤ 1 := by
    have hpow : (n : ℝ) ^ (-(δ / 2)) = ((n : ℝ) ^ (δ / 2))⁻¹ := Real.rpow_neg hnpos.le (δ / 2)
    rw [hpow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hoff_le
  calc _ ≤ E_fin n (fun ε => rieszW n a (gridTheta M j) ε * rieszW n a (gridTheta M l) ε) :=
        E_fin_mono hpt
    _ ≤ Real.exp (a ^ 2 * ∑ k : Fin n,
          Real.cos ((k : ℝ) * gridTheta M j) * Real.cos ((k : ℝ) * gridTheta M l)) := hprod_le
    _ ≤ Real.exp (8 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2))) :=
        Real.exp_le_exp.mpr hexp_arg_le
    _ ≤ 1 + 2 * (8 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2))) :=
        exp_le_one_add_two_mul (by positivity) harg_le1
    _ = 1 + 16 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2)) := by ring

/-- Sharp polynomial-decay lower bound for the maximum modulus on the unit circle:
for any `0 < δ ≤ 1 / 4`, eventually
`prob_fin n (fun ε => supModFin n ε < (1 - 2 * δ) * √(n log n)) ≤ n ^ (-(δ^2 / 8))`. -/
theorem lower_bound_prob {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      prob_fin n (fun ε => supModFin n ε < (1 - 2 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤
        (n : ℝ) ^ (-(δ ^ 2 / 8)) := by
  have hlog_div_n_1 : ∀ᶠ n : ℕ in atTop,
      16 * Real.log (n : ℝ) ≤ (n : ℝ) := by
    filter_upwards [eventually_log_pow_le_rpow 16 1 (by norm_num : (0 : ℝ) < 1)] with n hn
    simpa using hn
  have hcub_small : ∀ᶠ n : ℕ in atTop,
      16 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    eventually_log_pow_le_rpow 16 2 (by norm_num)
  have hM_big : ∀ᶠ n : ℕ in atTop,
      (4 : ℝ) ≤ (n : ℝ) ^ (1 - δ / 2) := by
    filter_upwards [eventually_log_pow_le_rpow 4 0 (by linarith : 0 < 1 - δ / 2)] with n hn
    simpa using hn
  have hoff_small : ∀ᶠ n : ℕ in atTop,
      8 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by
    filter_upwards [eventually_log_pow_le_rpow 8 1 (by positivity : 0 < δ / 2)] with n hn
    simpa using hn
  have htail2 : ∀ᶠ n : ℕ in atTop,
      (64 * Real.exp 1) ≤ (n : ℝ) ^ (δ ^ 2 / 16) := by
    filter_upwards [eventually_log_pow_le_rpow (64 * Real.exp 1) 0
      (by positivity : 0 < δ ^ 2 / 16)] with n hn
    simpa using hn
  have htail3 : ∀ᶠ n : ℕ in atTop,
      (64 * Real.exp 1 + 128) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (δ / 2 - δ ^ 2 / 8) := by
    have hexp_pos : 0 < δ / 2 - δ ^ 2 / 8 := by nlinarith
    filter_upwards [eventually_log_pow_le_rpow (64 * Real.exp 1 + 128) 1 hexp_pos] with n hn
    simpa using hn
  have hev_all : ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧
      16 * Real.log (n : ℝ) ≤ (n : ℝ) ∧
      16 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) ∧
      (4 : ℝ) ≤ (n : ℝ) ^ (1 - δ / 2) ∧
      8 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (δ / 2) ∧
      64 * Real.exp 1 ≤ (n : ℝ) ^ (δ ^ 2 / 16) ∧
      (64 * Real.exp 1 + 128) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (δ / 2 - δ ^ 2 / 8) := by
    filter_upwards [eventually_ge_atTop 3, hlog_div_n_1, hcub_small, hM_big,
      hoff_small, htail2, htail3] with n h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₀, hN₀⟩ := hev_all
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hn3, hlog_le_n, hcub_le, hM_ge4, hoff_le, htail_mu, htail_var⟩ := hN₀ n hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h3 : Real.exp 1 ≤ (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
  set a : ℝ := 2 * (1 - δ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  set L_minus : ℝ := (1 - 2 * δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  set L_plus : ℝ := (1 - δ / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  set M : ℕ := Nat.floor ((n : ℝ) ^ (1 - δ / 2))
  have hM_le : (M : ℝ) ≤ (n : ℝ) ^ (1 - δ / 2) := Nat.floor_le (by positivity)
  have hM_ge : (1 / 2) * (n : ℝ) ^ (1 - δ / 2) ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ (1 - δ / 2))
    linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := by linarith
    have : 1 < M := by exact_mod_cast this
    omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  let I : Signs n → ℝ := fun ε =>
    (∑ j : Fin M, truncW n a L_minus L_plus (gridTheta M j) ε) / (M : ℝ)
  -- Step 1: Average first moment lower bound μ = E[I]
  set μ : ℝ := E_fin n I
  have hμ_ge : 1 - 2 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) ≤ μ := by
    have hI_eq : μ = (∑ j : Fin M, E_fin n (truncW n a L_minus L_plus (gridTheta M j))) / (M : ℝ) := by
      dsimp only [μ, I]
      simp_rw [div_eq_inv_mul]
      rw [E_fin_mul_const, E_fin_sum]
    rw [hI_eq, le_div_iff₀ hMpos]
    calc (1 - 2 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16))) * (M : ℝ)
        = ∑ _j : Fin M, (1 - 2 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j : Fin M, E_fin n (truncW n a L_minus L_plus (gridTheta M j)) :=
          Finset.sum_le_sum fun j _ => by
            obtain ⟨hlo, hhi⟩ := gridTheta_cos_sq_bounds n hM1 j
            exact riesz_trunc_first_moment_ge hδ0 hδ1 hn3 (gridTheta M j) hlog_le_n hcub_le hlo hhi
  -- Step 2: Second moment upper bound E[I^2]
  have hE_I2 : E_fin n (fun ε => (I ε) ^ 2) ≤
      1 + 2 * Real.exp 1 * (n : ℝ) ^ (-(δ / 2)) +
        16 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2)) := by
    have hI2_eq : ∀ ε : Signs n, (I ε) ^ 2 =
        (1 / (M : ℝ) ^ 2) * ∑ j : Fin M, ∑ l : Fin M,
          truncW n a L_minus L_plus (gridTheta M j) ε *
            truncW n a L_minus L_plus (gridTheta M l) ε := by
      intro ε
      dsimp only [I]
      rw [div_pow, sq, Finset.sum_mul_sum]
      ring
    simp_rw [hI2_eq]
    rw [E_fin_mul_const, E_fin_sum]
    have hsum_in : ∀ j : Fin M,
        E_fin n (fun ε => ∑ l : Fin M,
          truncW n a L_minus L_plus (gridTheta M j) ε *
            truncW n a L_minus L_plus (gridTheta M l) ε) ≤
          Real.exp 1 * (n : ℝ) ^ (1 - δ) +
            (M : ℝ) * (1 + 16 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2))) := by
      intro j
      rw [E_fin_sum]
      have hterm : ∀ l : Fin M,
          E_fin n (fun ε => truncW n a L_minus L_plus (gridTheta M j) ε *
            truncW n a L_minus L_plus (gridTheta M l) ε) ≤
          (if l = j then Real.exp 1 * (n : ℝ) ^ (1 - δ)
           else 1 + 16 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2))) := by
        intro l
        split_ifs with hlj
        · rw [hlj]
          exact riesz_trunc_diag_le hδ0 hδ1 hn3 (gridTheta M j) hlog_le_n hcub_le
            (gridTheta_cos_sq_bounds n hM1 j).1
        · exact riesz_trunc_offdiag_le hδ0 hδ1 hn3 hM1 hlog_le_n hM_ge4 hM_le hoff_le (Ne.symm hlj)
      calc _ ≤ ∑ l : Fin M, (if l = j then Real.exp 1 * (n : ℝ) ^ (1 - δ)
              else 1 + 16 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2))) :=
            Finset.sum_le_sum fun l _ => hterm l
        _ ≤ ∑ l : Fin M, ((if l = j then Real.exp 1 * (n : ℝ) ^ (1 - δ) else 0) +
              (1 + 16 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2)))) := by
            refine Finset.sum_le_sum fun l _ => ?_
            split_ifs <;> linarith [show (0 : ℝ) ≤ 1 + 16 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2)) by positivity]
        _ = Real.exp 1 * (n : ℝ) ^ (1 - δ) +
              (M : ℝ) * (1 + 16 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2))) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j),
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_all := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hsum_in j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all
    have hdiag_div : Real.exp 1 * (n : ℝ) ^ (1 - δ) / (M : ℝ) ≤
        2 * Real.exp 1 * (n : ℝ) ^ (-(δ / 2)) := by
      rw [div_le_iff₀ hMpos]
      have hpow : (n : ℝ) ^ (-(δ / 2)) * (n : ℝ) ^ (1 - δ / 2) = (n : ℝ) ^ (1 - δ) := by
        rw [← Real.rpow_add hnpos]; congr 1; ring
      calc Real.exp 1 * (n : ℝ) ^ (1 - δ)
          = 2 * Real.exp 1 * (n : ℝ) ^ (-(δ / 2)) * ((1 / 2) * (n : ℝ) ^ (1 - δ / 2)) := by
              rw [← hpow]; ring
        _ ≤ 2 * Real.exp 1 * (n : ℝ) ^ (-(δ / 2)) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM_ge (by positivity)
    calc (1 / (M : ℝ) ^ 2) * ∑ j : Fin M, E_fin n (fun ε => ∑ l : Fin M,
            truncW n a L_minus L_plus (gridTheta M j) ε *
              truncW n a L_minus L_plus (gridTheta M l) ε)
        ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) * (Real.exp 1 * (n : ℝ) ^ (1 - δ) +
            (M : ℝ) * (1 + 16 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2))))) :=
          mul_le_mul_of_nonneg_left hsum_all (by positivity)
      _ = Real.exp 1 * (n : ℝ) ^ (1 - δ) / (M : ℝ) +
            (1 + 16 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2))) := by
          field_simp [hMpos.ne']
      _ ≤ 1 + 2 * Real.exp 1 * (n : ℝ) ^ (-(δ / 2)) +
            16 * Real.log (n : ℝ) * (n : ℝ) ^ (-(δ / 2)) := by linarith
  -- Step 3: Chebyshev on I = 0
  have hη₁_small : 2 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) ≤ 1 / 2 := by
    have hpow_le : (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) ≤ (n : ℝ) ^ (-(δ ^ 2 / 16)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith [sq_nonneg δ])
    have hinv : (n : ℝ) ^ (-(δ ^ 2 / 16)) = ((n : ℝ) ^ (δ ^ 2 / 16))⁻¹ :=
      Real.rpow_neg hnpos.le _
    have h1 : 2 * Real.exp 1 * (n : ℝ) ^ (-(δ ^ 2 / 16)) ≤ 1 / 2 := by
      rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith [Real.exp_pos 1]
    calc _ ≤ 2 * Real.exp 1 * (n : ℝ) ^ (-(δ ^ 2 / 16)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ 1 / 2 := h1
  have hμ_ge_half : 1 / 2 ≤ μ := by linarith
  have hμ_pos : 0 < μ := by linarith
  have hvar_eq : E_fin n (fun ε => (I ε - μ) ^ 2) = E_fin n (fun ε => (I ε) ^ 2) - μ ^ 2 := by
    have hsq : ∀ ε : Signs n, (I ε - μ) ^ 2 = (I ε) ^ 2 - (2 * μ) * I ε + μ ^ 2 := fun ε => by ring
    simp_rw [hsq]
    rw [E_fin_add, E_fin_sub, E_fin_mul_const, E_fin_const]
    change E_fin n (fun ε => (I ε) ^ 2) - 2 * μ * μ + μ ^ 2 = E_fin n (fun ε => (I ε) ^ 2) - μ ^ 2
    ring
  have himp : ∀ ε : Signs n, supModFin n ε < L_minus → μ ^ 2 ≤ (I ε - μ) ^ 2 := by
    intro ε hlt
    have hI0 : I ε = 0 := by
      dsimp only [I]
      have hzero : ∀ j : Fin M, truncW n a L_minus L_plus (gridTheta M j) ε = 0 := by
        intro j
        unfold truncW
        have hlt_j : realSum n (gridTheta M j) ε < L_minus :=
          (realSum_le_supModFin (gridTheta M j) ε).trans_lt hlt
        exact if_neg (fun h => (not_lt.mpr h.1) hlt_j)
      simp [hzero]
    rw [hI0, zero_sub, neg_sq]
  have hcheb : prob_fin n (fun ε => supModFin n ε < L_minus) ≤
      (E_fin n (fun ε => (I ε) ^ 2) - μ ^ 2) / μ ^ 2 := by
    rw [← hvar_eq]
    exact prob_fin_le_E_fin_div (sq_pos_of_pos hμ_pos) (fun _ => sq_nonneg _) himp
  have hμ_sq_ge : 1 - 4 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) ≤ μ ^ 2 := by
    have h1 : (1 - 2 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16))) ^ 2 ≤ μ ^ 2 :=
      sq_le_sq' (by linarith) hμ_ge
    have hsq : 0 ≤ (2 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16))) ^ 2 := sq_nonneg _
    have hid : (1 - 2 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16))) ^ 2 =
        1 - 4 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) +
          (2 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16))) ^ 2 := by ring
    linarith
  have hnum_le : E_fin n (fun ε => (I ε) ^ 2) - μ ^ 2 ≤
      4 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) +
      (2 * Real.exp 1 + 16 * Real.log (n : ℝ)) * (n : ℝ) ^ (-(δ / 2)) := by
    linarith
  have hden_ge : 1 / 4 ≤ μ ^ 2 := by
    have := sq_le_sq' (by linarith) hμ_ge_half
    linarith
  have hterm1 : 16 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) ≤
      (1 / 2) * (n : ℝ) ^ (-(δ ^ 2 / 8)) := by
    have hpow : (n : ℝ) ^ (δ ^ 2 / 16) * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) =
        (n : ℝ) ^ (-(δ ^ 2 / 8)) := by
      rw [← Real.rpow_add hnpos]; congr 1; ring
    have h1 : 16 * Real.exp 1 ≤ (1 / 2) * (n : ℝ) ^ (δ ^ 2 / 16) := by
      linarith only [htail_mu, Real.exp_pos 1]
    calc 16 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16))
        ≤ ((1 / 2) * (n : ℝ) ^ (δ ^ 2 / 16)) * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / 2) * ((n : ℝ) ^ (δ ^ 2 / 16) * (n : ℝ) ^ (-(3 * δ ^ 2 / 16))) := by ring
      _ = (1 / 2) * (n : ℝ) ^ (-(δ ^ 2 / 8)) := by rw [hpow]
  have hterm2 : 4 * (2 * Real.exp 1 + 16 * Real.log (n : ℝ)) * (n : ℝ) ^ (-(δ / 2)) ≤
      (1 / 2) * (n : ℝ) ^ (-(δ ^ 2 / 8)) := by
    have hpow : (n : ℝ) ^ (δ / 2 - δ ^ 2 / 8) * (n : ℝ) ^ (-(δ / 2)) =
        (n : ℝ) ^ (-(δ ^ 2 / 8)) := by
      rw [← Real.rpow_add hnpos]; congr 1; ring
    have h1 : 4 * (2 * Real.exp 1 + 16 * Real.log (n : ℝ)) ≤
        (1 / 2) * (n : ℝ) ^ (δ / 2 - δ ^ 2 / 8) := by
      have hlog_mul : 2 * Real.exp 1 ≤ 2 * Real.exp 1 * Real.log (n : ℝ) :=
        le_mul_of_one_le_right (by positivity) hlog_ge1
      have hre_log : 0 ≤ Real.exp 1 * Real.log (n : ℝ) := mul_nonneg (Real.exp_pos 1).le hlog_pos.le
      linarith only [hlog_mul, htail_var, hre_log, hlog_pos]
    calc 4 * (2 * Real.exp 1 + 16 * Real.log (n : ℝ)) * (n : ℝ) ^ (-(δ / 2))
        ≤ ((1 / 2) * (n : ℝ) ^ (δ / 2 - δ ^ 2 / 8)) * (n : ℝ) ^ (-(δ / 2)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / 2) * ((n : ℝ) ^ (δ / 2 - δ ^ 2 / 8) * (n : ℝ) ^ (-(δ / 2))) := by ring
      _ = (1 / 2) * (n : ℝ) ^ (-(δ ^ 2 / 8)) := by rw [hpow]
  have hvar_nn : 0 ≤ E_fin n (fun ε => (I ε) ^ 2) - μ ^ 2 := by
    rw [← hvar_eq]; exact E_fin_nonneg (fun _ => sq_nonneg _)
  calc prob_fin n (fun ε => supModFin n ε < L_minus)
      ≤ (E_fin n (fun ε => (I ε) ^ 2) - μ ^ 2) / μ ^ 2 := hcheb
    _ ≤ (E_fin n (fun ε => (I ε) ^ 2) - μ ^ 2) / (1 / 4) :=
        div_le_div_of_nonneg_left hvar_nn (by norm_num) hden_ge
    _ = 4 * (E_fin n (fun ε => (I ε) ^ 2) - μ ^ 2) := by ring
    _ ≤ 16 * Real.exp 1 * (n : ℝ) ^ (-(3 * δ ^ 2 / 16)) +
          4 * (2 * Real.exp 1 + 16 * Real.log (n : ℝ)) * (n : ℝ) ^ (-(δ / 2)) := by linarith
    _ ≤ (1 / 2) * (n : ℝ) ^ (-(δ ^ 2 / 8)) + (1 / 2) * (n : ℝ) ^ (-(δ ^ 2 / 8)) :=
        add_le_add hterm1 hterm2
    _ = (n : ℝ) ^ (-(δ ^ 2 / 8)) := by ring

end MainLowerBound

end RandomPoly
