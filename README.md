# Erdős Problem #523 (`JSP-000419`) — Lean 4 Formalization

A clean-room, self-contained Lean 4 (`v4.31.0`, Mathlib `v4.31.0`) formalization of **Erdős Problem #523** (Salem–Zygmund 1954 / Halász 1973), proving that for a random polynomial
$$f_n(z) = \sum_{k=0}^{n} \varepsilon_k z^k$$
with i.i.d. uniform coefficients $\varepsilon_k \in \{-1, +1\}$, almost surely
$$\lim_{n \to \infty} \frac{\max_{|z| = 1} |f_n(z)|}{\sqrt{n \log n}} = 1.$$

## Main Formalized Theorems

- `Erdos523.halasz_almost_surely` ([`RandomPoly/Main.lean`](RandomPoly/Main.lean)):
  $$\forall^{\text{a.e.}} \omega \sim \mu_{\text{Rad}},\quad \frac{\max_{|z|=1} |f_n(\omega, z)|}{\sqrt{n \log n}} \xrightarrow[n \to \infty]{} 1.$$
- `Erdos523.erdos_523` ([`RandomPoly/Main.lean`](RandomPoly/Main.lean)):
  $$\exists C > 0,\quad \forall^{\text{a.e.}} \omega \sim \mu_{\text{Rad}},\quad \frac{\max_{|z|=1} |f_n(\omega, z)|}{\sqrt{n \log n}} \xrightarrow[n \to \infty]{} C.$$
- `Erdos523.halasz_in_probability` ([`RandomPoly/Main.lean`](RandomPoly/Main.lean)):
  Convergence in probability on the finite uniform space `Signs (n + 1)` with explicit polynomial tail decay.

## Proof Architecture

Rather than relying on a two-dimensional Central Limit Theorem, Berry–Esseen estimates, or continuous Riesz integration, the proof is 100% elementary and self-contained:

1. **`RandomPoly/Elementary.lean`**: Elementary calculus bounds on $\cosh$, $\sinh$, and $1 + x \le \exp(x - x^2/2 + |x|^3)$; Dirichlet cosine telescoping bounds; Bernstein-type derivative inequality $\|P'(z)\| \le e \cdot n \cdot \max_{|w|=1} \|P(w)\|$ derived directly from the Maximum Modulus Principle and Cauchy's derivative bound; and finite angle/direction grid discretization.
2. **`RandomPoly/UpperBound.lean`**: Finite uniform Rademacher space `Signs n`, exact product-expectation independence identity, Hoeffding's inequality, and a bulk vs. near-$\{0, \pi\}$ union bound yielding polynomial tail decay $\mathbb{P}(\max_{|z|=1} |f_n(z)| > (1 + \delta)\sqrt{n \log n}) \le n^{-\delta/4}$.
3. **`RandomPoly/LowerBound.lean`**: Truncated discrete Riesz product $W^{**}(\theta_j) = \prod_{k=0}^{n-1}(1 + a\varepsilon_k \cos(k\theta_j)) \cdot \mathbf{1}_{[L_-, L_+]}(\operatorname{Re} f_n(e^{i\theta_j}))$ averaged over $M = \lfloor n^{1 - \delta/2}\rfloor$ grid points in $[\pi/6, 5\pi/6]$, with exact finite product expectations, tilted exponential truncation tails, diagonal/off-diagonal second-moment control, and Chebyshev's inequality yielding $\mathbb{P}(\max_{|z|=1} |f_n(z)| < (1 - 2\delta)\sqrt{n \log n}) \le n^{-\delta^2/8}$.
4. **`RandomPoly/LevyBorelCantelli.lean`**: Finite Lévy maximal inequality on `Signs L` via an explicit sign-reflection involution on first-hitting events, and the infinite product measure `rademacherMeasure := Measure.infinitePi (fun _ => bernoulliHalf)` with exact shifted cylinder projection.
5. **`RandomPoly/Main.lean`**: Geometric subsequence $n_r = \lfloor (1 + \eta)^r \rfloor$, maximal block fluctuation control via Lévy's inequality, First Borel–Cantelli, and countable intersection over rational accuracies to obtain almost-sure convergence to $C = 1$.

## Verification

```bash
lake build
lake env lean AxiomAudit.lean
```

All main theorems depend strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, zero `native_decide`, and zero compiler warnings.

## Author & Attribution

- **Author:** Lluis Eriksson (`@lluiseriksson`), Independent Researcher, Östersund, Sweden (`editor@airr.science`)
- **AI Assistance Disclosure:** Formalized with assistance from Google Antigravity.
- **License:** MIT (code) / CC-BY-4.0 (documentation).
- **References:**
  - R. Salem & A. Zygmund (1954), *Some properties of trigonometric series whose terms have random signs*, Acta Math. 91, 245–301.
  - G. Halász (1973), *On a result of Salem and Zygmund concerning random polynomials*, Studia Sci. Math. Hungar. 8, 369–377.
  - Erdős Problems #523: https://www.erdosproblems.com/523
