import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 0

/-!
# Blueprint: Irrationality of rapidly converging series (Erdős–Graham 1051)

Source: Barreto, Kang, Kim, Kovač, Zhang, *Irrationality of rapidly converging series:
A problem of Erdős and Graham*.

This file encodes the mathematical content of the paper as a LeanArchitect
dependency graph. Each `@[blueprint]` node is either a definition (global
context), or a lemma/theorem (in the DAG). Every lemma and theorem is a
`sorry` placeholder to be discharged by downstream formalizers.

Target theorems (from `problem.txt`):
* `thm:erdos1051-question` — affirmative answer to the reframed Erdős–Graham
  Question 1051.
* `thm:erdos1051-sharp-T1` — Part (T1) of the sharp theorem (irrationality under
  $\lim a_n^{1/\psi^n} = \infty$).
* `thm:erdos1051-sharp-T2` — Part (T2) of the sharp theorem (sharpness via a
  rational-sum sequence with $\lim a_n^{1/\psi^n} = C$).
* `thm:erdos1051-gen` — the generalization with weight tuple $\mathbf{w}$ and
  numerator sequence $\{b_n\}$.

Node layout: Tier 1 (definitions) → Tier 2 (root-property and analytic lemmas) →
Tier 3 (case-decomposition of the main proposition) → Tier 4 (negative-result
infrastructure) → Tier 5 (target theorems).
-/

/-! ## Tier 1 — Basic definitions -/

@[blueprint "def:P-w"
  (statement := /-- Given a positive integer $d$ and a tuple of non-negative integers
$\mathbf{w}=(w_0,w_1,\dots,w_{d-1})$, the polynomial $P_{\mathbf{w}} : \mathbb{R} \to \mathbb{R}$
is defined by
$$P_{\mathbf{w}}(x) \coloneqq (x-1)\sum_{j=0}^{d-1} w_j x^j - W x^{d-1}, \qquad W \coloneqq \max\{w_0,\dots,w_{d-1}\}.$$
For $j \ge d$ the argument $w_j$ is ignored. -/)
  (title := /-- The polynomial $P_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def P_w (d : ℕ) (w : ℕ → ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * x ^ j)
    - (((Finset.range d).sup w : ℕ) : ℝ) * x ^ (d - 1)

@[blueprint "def:tilde-P-w"
  (statement := /-- Given a positive integer $d$ and a tuple of non-negative integers
$\mathbf{w}=(w_0,w_1,\dots,w_{d-1})$, the polynomial $\widetilde{P}_{\mathbf{w}} : \mathbb{R} \to \mathbb{R}$
is defined by
$$\widetilde{P}_{\mathbf{w}}(x) \coloneqq (x-1)\sum_{j=0}^{d-1} w_j x^j - x^{d-1}.$$ -/)
  (title := /-- The polynomial $\widetilde{P}_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def tilde_P_w (d : ℕ) (w : ℕ → ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * x ^ j) - x ^ (d - 1)

@[blueprint "def:c-w"
  (statement := /-- Given a positive integer $d$ and a tuple of non-negative integers
$\mathbf{w}=(w_0,\dots,w_{d-1})$ with $w_{d-1} \ge 1$, the constant $c_{\mathbf{w}}$
is defined to be the infimum of the set of positive real roots of $P_{\mathbf{w}}$,
$$c_{\mathbf{w}} \coloneqq \inf \{x \in \mathbb{R} : x > 0 \;\wedge\; P_{\mathbf{w}}(x) = 0\},$$
using the convention $\inf \emptyset = 0$ for parameters outside the intended scope.
See \cref{lem:c-w-property} for the defining identity. -/)
  (title := /-- The constant $c_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def c_w (d : ℕ) (w : ℕ → ℕ) : ℝ :=
  sInf { x : ℝ | 0 < x ∧ P_w d w x = 0 }

@[blueprint "def:tilde-c-w"
  (statement := /-- Given a positive integer $d$ and a tuple of non-negative integers
$\mathbf{w}=(w_0,\dots,w_{d-1})$ with $w_{d-1} \ge 1$, the constant $\tilde{c}_{\mathbf{w}}$
is defined to be the supremum of the set of positive real roots of $\widetilde{P}_{\mathbf{w}}$,
$$\tilde{c}_{\mathbf{w}} \coloneqq \sup \{x \in \mathbb{R} : x > 0 \;\wedge\; \widetilde{P}_{\mathbf{w}}(x) = 0\},$$
using the convention $\sup \emptyset = 0$ for parameters outside the intended scope.
See \cref{lem:tilde-c-w-property} for the location property. -/)
  (title := /-- The constant $\tilde{c}_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def tilde_c_w (d : ℕ) (w : ℕ → ℕ) : ℝ :=
  sSup { x : ℝ | 0 < x ∧ tilde_P_w d w x = 0 }

@[blueprint "def:psi-d"
  (statement := /-- For a positive integer $d$, the constant $\psi_d$ is defined as
$c_{\mathbf{w}}$ applied to the all-ones weight tuple $\mathbf{w} = (1,1,\dots,1)$
of length $d$. In this case $W = 1$ and the polynomial reduces to
$P_{\mathbf{w}}(x) = x^d - x^{d-1} - 1$, so $\psi_d$ is the unique positive solution
to $\psi^d = \psi^{d-1} + 1$. -/)
  (title := /-- The constant $\psi_d$ -/)
  (latexEnv := "definition")]
noncomputable def psi_d (d : ℕ) : ℝ :=
  c_w d (fun _ => 1)

@[blueprint "def:S-w"
  (statement := /-- Given a positive integer $d$, a non-negative integer weight tuple
$\mathbf{w} = (w_0,\dots,w_{d-1})$, and two positive-integer sequences $\{a_n\}_{n=1}^\infty$
and $\{b_n\}_{n=1}^\infty$, the (possibly divergent) weighted series
$$S_{\mathbf{w}}(\{a_n\}, \{b_n\}) \coloneqq \sum_{n=1}^\infty \frac{b_n}{a_n^{w_0} a_{n+1}^{w_1} \cdots a_{n+d-1}^{w_{d-1}}}$$
is realised as the unconditional sum; when the series does not converge the value is
$0$ by the convention for `tsum`. -/)
  (title := /-- The weighted series $S_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def S_w (d : ℕ) (w : ℕ → ℕ) (a b : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (b (n + 1) : ℝ) / ∏ j ∈ Finset.range d, (a (n + 1 + j) : ℝ) ^ (w j)

/-! ## Tier 2 — Root-property and analytic lemmas -/

@[blueprint "lem:c-w-property"
  (statement := /-- For every positive integer $d$ and every tuple of non-negative
integers $\mathbf{w}=(w_0,\dots,w_{d-1})$ with $w_{d-1} \ge 1$, the constant
$c_{\mathbf{w}}$ satisfies
\begin{enumerate}
\item $c_{\mathbf{w}} > 1$;
\item $P_{\mathbf{w}}(c_{\mathbf{w}}) = 0$; and
\item for every real $x > 0$, the equation $P_{\mathbf{w}}(x) = 0$ holds if and only if $x = c_{\mathbf{w}}$.
\end{enumerate} -/)
  (proof := /-- The polynomial $P_{\mathbf{w}}$ is strictly negative on $(0,1]$: for
$x \in (0,1]$ the term $(x-1)\sum_{j=0}^{d-1} w_j x^j$ is at most $0$, while
$-W x^{d-1} < 0$ because $W \ge w_{d-1} \ge 1 > 0$. Rewrite
$$P_{\mathbf{w}}(x) = (x-1) Q(x) - W,\quad Q(x) \coloneqq w_{d-1} x^{d-1} - \sum_{j=0}^{d-2}(W - w_j) x^j.$$
Descartes' rule of signs applied to $Q$ shows that $P_{\mathbf{w}}$ has exactly one real
root in $(1,\infty)$. Combining with the first observation, the set
$\{x > 0 : P_{\mathbf{w}}(x) = 0\}$ has exactly one element, and that element lies in
$(1,\infty)$. By the definition of $c_{\mathbf{w}}$ as the infimum of this singleton,
the three properties follow. -/)
  (title := /-- Defining properties of $c_{\mathbf{w}}$ -/)
  (latexEnv := "lemma")]
lemma c_w_property (d : ℕ) (hd : 1 ≤ d) (w : ℕ → ℕ) (hwd : 1 ≤ w (d - 1)) :
    1 < c_w d w ∧ P_w d w (c_w d w) = 0 ∧
      ∀ x : ℝ, 0 < x → P_w d w x = 0 → x = c_w d w := by
  sorry

@[blueprint "lem:tilde-c-w-property"
  (statement := /-- For every positive integer $d$ and every tuple of non-negative
integers $\mathbf{w}=(w_0,\dots,w_{d-1})$ with $w_{d-1} \ge 1$, the constant
$\tilde{c}_{\mathbf{w}}$ satisfies $\tilde{c}_{\mathbf{w}} > 1$ and
$\widetilde{P}_{\mathbf{w}}(\tilde{c}_{\mathbf{w}}) = 0$. -/)
  (proof := /-- Evaluating at $1$ gives $\widetilde{P}_{\mathbf{w}}(1) = 0 \cdot \sum_{j=0}^{d-1} w_j - 1 = -1 < 0$,
while $\widetilde{P}_{\mathbf{w}}$ has degree $d \ge 1$ with leading coefficient
$w_{d-1} \ge 1 > 0$, so $\widetilde{P}_{\mathbf{w}}(x) \to +\infty$ as $x \to \infty$.
By the intermediate value theorem, $\widetilde{P}_{\mathbf{w}}$ has at least one real
root in the open interval $(1,\infty)$. The set of positive real roots of the non-zero
polynomial $\widetilde{P}_{\mathbf{w}}$ is finite and bounded above, hence its supremum
$\tilde{c}_{\mathbf{w}}$ is attained. Since the set contains an element of $(1,\infty)$,
its supremum lies in $(1,\infty)$, proving both claims. -/)
  (title := /-- Location property of $\tilde{c}_{\mathbf{w}}$ -/)
  (latexEnv := "lemma")]
lemma tilde_c_w_property (d : ℕ) (hd : 1 ≤ d) (w : ℕ → ℕ) (hwd : 1 ≤ w (d - 1)) :
    1 < tilde_c_w d w ∧ tilde_P_w d w (tilde_c_w d w) = 0 := by
  sorry

@[blueprint "lem:mahler-criterion"
  (statement := /-- Let $\{z_n\}_{n=1}^\infty$ be a sequence of non-negative rational
numbers such that the real-cast series $\sum_{n=1}^\infty (z_n)_{\mathbb{R}}$ is
summable and such that $z_n > 0$ for infinitely many $n \in \mathbb{N}$. Let
$\{D_N\}_{N=1}^\infty$ be a sequence of positive integers such that for every
$N \in \mathbb{N}$ the rational number $D_N \sum_{n=1}^N z_n$ is an integer (equivalently,
has denominator $1$ in lowest terms). If
$$\liminf_{N\to\infty} D_N\Big(\sum_{n=1}^\infty z_n - \sum_{n=1}^N z_n\Big) \le 0,$$
then the real sum $\sum_{n=1}^\infty (z_n)_{\mathbb{R}}$ is irrational. -/)
  (proof := /-- We prove the contrapositive. Suppose $S \coloneqq \sum_{n=1}^\infty z_n$
is rational, say $S = p/q$ in lowest terms with $q \in \mathbb{N}$ positive. For each
$N \in \mathbb{N}$, $D_N\bigl(S - \sum_{n=1}^N z_n\bigr)$ is a difference of rationals,
hence rational; its denominator divides $q$ by the integrality hypothesis on partial
sums. Moreover $D_N(S - \sum_{n=1}^N z_n) > 0$, since by hypothesis $z_n > 0$ for
infinitely many $n$ and the remaining $z_n$ are non-negative. A positive rational with
denominator dividing $q$ is at least $1/q > 0$. Taking the $\liminf$ yields
$$\liminf_{N\to\infty} D_N\Bigl(S - \sum_{n=1}^N z_n\Bigr) \ge 1/q > 0,$$
contradicting the hypothesis. -/)
  (title := /-- Mahler's irrationality criterion -/)
  (latexEnv := "lemma")]
lemma mahler_criterion (z : ℕ → ℚ)
    (hz_nonneg : ∀ n, 0 ≤ z n)
    (hz_summable : Summable fun n => (z n : ℝ))
    (hz_inf_pos : ∀ N, ∃ n, N ≤ n ∧ 0 < z n)
    (D : ℕ → ℕ) (hD_pos : ∀ N, 1 ≤ D N)
    (hD_int : ∀ N, ((D N : ℚ) * ∑ n ∈ Finset.range N, z n).den = 1)
    (hliminf : Filter.liminf
        (fun N : ℕ => (D N : ℝ) *
          ((∑' n, (z n : ℝ)) - ∑ n ∈ Finset.range N, (z n : ℝ)))
        Filter.atTop ≤ 0) :
    Irrational (∑' n, (z n : ℝ)) := by
  sorry

@[blueprint "lem:borel-peak"
  (statement := /-- Let $\{\delta_n\}_{n=1}^\infty$ and $\{\mu_n\}_{n=1}^\infty$ be
sequences of positive real numbers such that $\sum_{n=1}^\infty \delta_n < \infty$
and such that $\mu$ is unbounded above in the sense that for every $M \in \mathbb{R}$
the set $\{n : \mu_n > M\}$ is infinite (equivalently, $\limsup_{n\to\infty} \mu_n = \infty$).
Then the peak set
$$\mathcal{P} \coloneqq \bigl\{m \in \mathbb{N} : \forall\, n \le m,\; (1 + \delta_m)\,\mu_n < \mu_{m+1}\bigr\}$$
is an infinite subset of $\mathbb{N}$. -/)
  (proof := /-- Suppose for contradiction that $\mathcal{P}$ is finite, and let $n_0$ be
its largest element (taking $n_0 = 0$ if $\mathcal{P} = \emptyset$). Then for every
integer $n \ge n_0 + 1$, the failure $n \notin \mathcal{P}$ means there exists some
$k \le n$ with $\mu_{n+1} \le (1 + \delta_n) \mu_k$. Iterating, for each $n \ge n_0 + 1$
we obtain
$$\mu_{n+1} \le \mu_{n_0+1} \prod_{k=n_0+1}^n (1 + \delta_k) \le \mu_{n_0+1} \prod_{k=1}^\infty (1 + \delta_k).$$
By Weierstrass' test and the summability of $\{\delta_n\}$,
$\prod_{k=1}^\infty (1 + \delta_k) \le \exp\bigl(\sum_{k=1}^\infty \delta_k\bigr) < \infty$.
Hence the sequence $\{\mu_n\}$ is bounded above by $\mu_{n_0+1} \cdot C$ for some finite $C$,
which contradicts the hypothesis that $\{n : \mu_n > M\}$ is infinite for every $M$. -/)
  (title := /-- The Borel peak lemma -/)
  (latexEnv := "lemma")]
lemma borel_peak (δ μ : ℕ → ℝ)
    (hδ_pos : ∀ n, 0 < δ n)
    (hμ_pos : ∀ n, 0 < μ n)
    (hδ_summable : Summable δ)
    (hμ_unbounded : ∀ M : ℝ, {n : ℕ | M < μ n}.Infinite) :
    { m : ℕ | ∀ n ≤ m, (1 + δ m) * μ n < μ (m + 1) }.Infinite := by
  sorry

@[blueprint "lem:integral-weighted-pattern-poly"
  (statement := /-- Let $\eta$ and $\tau$ be real numbers with $0 \le \eta < \tau$.
Then there exists a finite constant $C = C(\eta, \tau) > 0$ with the following
property: for every monotonically increasing sequence of real numbers
$e \le x_1 \le x_2 \le \cdots$, for every non-negative real sequence $\{y_k\}_{k=1}^\infty$
with $y_k \le k^\eta$ for all $k \ge 1$, and for every pair of integers $1 \le Q \le R$
such that $x_k \ge k^{1+\tau}$ for all $k \in [Q,R]$, one has
$$\sum_{k=Q}^R \frac{y_k}{x_k} \;\le\; \frac{C}{x_Q^{(\tau-\eta)/(1+\tau)}}.$$ -/)
  (proof := /-- Decompose $[Q,R]$ dyadically by defining for each non-negative integer
$j$ the subset $I(j) \coloneqq \{k \in [Q,R] : 2^j x_Q \le x_k \le 2^{j+1} x_Q\}$. Then
$$\sum_{k=Q}^R \frac{y_k}{x_k} \le \sum_{j \ge 0} \sum_{k \in I(j)} \frac{y_k}{x_k}
\le \sum_{j \ge 0} \frac{\sum_{k \in I(j)} y_k}{2^j x_Q}.$$
For every $k \in I(j)$, the hypothesis $x_k \ge k^{1+\tau}$ yields
$k^{(1+\tau)\eta} \le x_k^\eta \le (2^{j+1} x_Q)^\eta$, i.e., $y_k^{1+\tau} \le (2^{j+1} x_Q)^\eta$
and in particular $y_k \le (2^{j+1} x_Q)^{\eta/(1+\tau)}$. Furthermore, every $k \in I(j)$
satisfies $k \le (2^{j+1} x_Q)^{1/(1+\tau)}$, whence $\#I(j) \le (2^{j+1} x_Q)^{1/(1+\tau)}$.
Multiplying,
$$\sum_{k \in I(j)} y_k \le (2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}.$$
Substituting back,
$$\sum_{k=Q}^R \frac{y_k}{x_k} \le \sum_{j \ge 0} \frac{(2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}}{2^j x_Q}
= \frac{2^{(1+\eta)/(1+\tau)}}{x_Q^{(\tau-\eta)/(1+\tau)}} \sum_{j \ge 0} 2^{-j(\tau-\eta)/(1+\tau)}.$$
Since $\tau > \eta$, the geometric sum converges to a finite constant depending only on
$\eta$ and $\tau$, giving the claim. -/)
  (title := /-- Dyadic bound under polynomial growth -/)
  (latexEnv := "lemma")]
lemma integral_weighted_pattern_poly (η τ : ℝ) (hη : 0 ≤ η) (hητ : η < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℕ → ℝ) (Q R : ℕ),
      Monotone x →
      (∀ k, 1 ≤ k → Real.exp 1 ≤ x k) →
      (∀ k, 1 ≤ k → 0 ≤ y k ∧ y k ≤ (k : ℝ) ^ η) →
      1 ≤ Q → Q ≤ R →
      (∀ k, Q ≤ k → k ≤ R → (k : ℝ) ^ (1 + τ) ≤ x k) →
      ∑ k ∈ Finset.Icc Q R, y k / x k ≤ C / (x Q) ^ ((τ - η) / (1 + τ)) := by
  sorry

@[blueprint "lem:integral-weighted-pattern-exp"
  (statement := /-- Let $\eta \ge 0$ be a real number. Then there exists a finite
constant $C = C(\eta) > 0$ with the following property: for every monotonically
increasing sequence of real numbers $e \le x_1 \le x_2 \le \cdots$, for every
non-negative real sequence $\{y_k\}_{k=1}^\infty$ with $y_k \le k^\eta$ for all
$k \ge 1$, and for every pair of integers $1 \le Q \le R$ such that $x_k \ge e^k$
for all $k \in [Q,R]$, one has
$$\sum_{k=Q}^R \frac{y_k}{x_k} \;\le\; \frac{C\,(\log x_Q)^{1+\eta}}{x_Q}.$$ -/)
  (proof := /-- Decompose $[Q,R]$ dyadically by defining for each non-negative integer
$j$ the subset $I(j) \coloneqq \{k \in [Q,R] : 2^j x_Q \le x_k \le 2^{j+1} x_Q\}$, and
substitute the usual telescoping bound $\sum_{k=Q}^R y_k/x_k \le \sum_{j\ge 0}(\sum_{k\in I(j)} y_k)/(2^j x_Q)$.
For every $k \in I(j)$, the
hypothesis $e^k \le x_k \le 2^{j+1} x_Q$ yields $k \le \log(2^{j+1} x_Q) \le (j+1)\log 2 + \log x_Q$,
so $k$ (and hence $y_k \le k^\eta$) is bounded by a constant multiple of
$j + \log x_Q$. Using $\#I(j) \ll j + \log x_Q$ similarly, we obtain
$\sum_{k \in I(j)} y_k \ll (j + \log x_Q)^{1+\eta}$. Hence
$$\sum_{k=Q}^R \frac{y_k}{x_k} \le \sum_{j \ge 0} \frac{\sum_{k \in I(j)} y_k}{2^j x_Q}
\ll \sum_{j \ge 0} \frac{(j + \log x_Q)^{1+\eta}}{2^j x_Q} \ll \frac{(\log x_Q)^{1+\eta}}{x_Q},$$
where the last inequality uses the standard estimate
$\sum_{j \ge 0} (j+L)^{1+\eta}/2^j \ll L^{1+\eta}$ for $L \ge 1$. -/)
  (title := /-- Dyadic bound under exponential growth -/)
  (latexEnv := "lemma")]
lemma integral_weighted_pattern_exp (η : ℝ) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℕ → ℝ) (Q R : ℕ),
      Monotone x →
      (∀ k, 1 ≤ k → Real.exp 1 ≤ x k) →
      (∀ k, 1 ≤ k → 0 ≤ y k ∧ y k ≤ (k : ℝ) ^ η) →
      1 ≤ Q → Q ≤ R →
      (∀ k, Q ≤ k → k ≤ R → Real.exp (k : ℝ) ≤ x k) →
      ∑ k ∈ Finset.Icc Q R, y k / x k ≤ C * (Real.log (x Q)) ^ (1 + η) / x Q := by
  sorry

@[blueprint "lem:local-peak"
  (statement := /-- Fix a positive integer $d$ and a weight tuple
$\mathbf{w} = (w_0,\dots,w_{d-1})$ of non-negative integers with $w_{d-1} \ge 1$. Set
$W \coloneqq \max\{w_0,\dots,w_{d-1}\}$ and $c \coloneqq c_{\mathbf{w}}$. Let
$\{a_n\}_{n=1}^\infty$ be a sequence of positive integers and set $\mu_n \coloneqq \frac{\log a_n}{c^n}$.
Suppose integers $P, Q$ satisfy $1 \le P$ and $Q + 2 \ge P + d$ (equivalently $Q \ge P + d - 2$) and
$$\Bigl(1 + \frac{1}{Q^2}\Bigr)\,\mu_k < \mu_{Q+1}\qquad \text{for every } k \in [P, Q].$$
Then
$$\frac{(a_P a_{P+1} \cdots a_Q)^W}{\prod_{j=0}^{d-1} a_{Q-d+2+j}^{w_j}} \;\le\; a_{Q+1}^{-1/(Q^2+1)}.$$ -/)
  (proof := /-- Set $Q_0 \coloneqq Q - d + 2 \ge P$. Because $c = c_{\mathbf{w}}$ is a root
of $P_{\mathbf{w}}$ by \cref{lem:c-w-property}, we have $W c^{d-1} = (c-1) \sum_{j=0}^{d-1} w_j c^j$,
and therefore
$$W \sum_{k=P}^Q c^k \;\le\; W \sum_{k=1}^Q c^k \;\le\; \frac{W c^{Q+1}}{c-1}
\;=\; c^{Q_0}\sum_{j=0}^{d-1} w_j c^j.$$
Using the definitions of $\mu_k$ and the denominator
$\prod_{j=0}^{d-1} a_{Q_0+j}^{w_j} = \exp\bigl(\sum_{j=0}^{d-1} w_j c^{Q_0+j} \mu_{Q_0+j}\bigr)$,
the logarithm of the target ratio equals
$$W \sum_{k=P}^{Q} c^k \mu_k - \sum_{k=Q_0}^{Q+1} w_{k-Q_0} c^k \mu_k.$$
Split the first sum at $Q_0$ and write the difference as
$$\sum_{k=P}^{Q_0-1} W c^k \mu_k + \sum_{k=Q_0}^Q (W - w_{k-Q_0}) c^k \mu_k - w_{d-1} c^{Q+1} \mu_{Q+1}.$$
The hypothesis $\mu_k < \mu_{Q+1}/(1+\delta_Q)$ with $\delta_Q = 1/Q^2$ for $k \in [P,Q]$
(non-negativity of $W - w_{k-Q_0}$ being used for $k \in [Q_0, Q]$) together with the
polynomial identity above yields
$$\le\; \frac{\mu_{Q+1}}{1 + \delta_Q}\,\Bigl(W \sum_{k=P}^Q c^k - c^{Q_0} \sum_{j=0}^{d-2} w_j c^j\Bigr) - w_{d-1} c^{Q+1} \mu_{Q+1}
\;\le\; \frac{-\delta_Q\, \mu_{Q+1}}{1 + \delta_Q}\, w_{d-1} c^{Q+1}.$$
Since $w_{d-1} \ge 1$ and $\delta_Q/(1 + \delta_Q) = 1/(Q^2+1)$, the upper bound simplifies
to $-c^{Q+1}\mu_{Q+1}/(Q^2+1) = -\log a_{Q+1}/(Q^2+1)$. Exponentiating gives the claim. -/)
  (title := /-- Local peak inequality -/)
  (latexEnv := "lemma")]
lemma local_peak (d : ℕ) (hd : 1 ≤ d) (w : ℕ → ℕ) (hwd : 1 ≤ w (d - 1))
    (a : ℕ → ℕ) (ha_pos : ∀ n, 1 ≤ a n)
    (P Q : ℕ) (hP : 1 ≤ P) (hPQ : P + d ≤ Q + 2)
    (hpeak : ∀ k, P ≤ k → k ≤ Q →
      (1 + 1 / (Q : ℝ) ^ 2) * (Real.log (a k) / (c_w d w) ^ k)
        < Real.log (a (Q + 1)) / (c_w d w) ^ (Q + 1)) :
    (∏ k ∈ Finset.Icc P Q, (a k : ℝ)) ^ ((Finset.range d).sup w) /
      (∏ j ∈ Finset.range d, (a (Q - d + 2 + j) : ℝ) ^ (w j)) ≤
        (a (Q + 1) : ℝ) ^ (-(1 : ℝ) / ((Q : ℝ) ^ 2 + 1)) := by
  sorry_using [c_w_property]

@[blueprint "lem:liminf-implies-lim-infty"
  (statement := /-- For every sequence $\{a_n\}_{n=1}^\infty$ of positive real numbers
and every pair of real numbers $\theta, \vartheta$ with $1 < \theta < \vartheta$, the
condition $\liminf_{n\to\infty} a_n^{1/\vartheta^n} > 1$ implies
$\lim_{n\to\infty} a_n^{1/\theta^n} = \infty$. -/)
  (proof := /-- Suppose $\liminf_{n\to\infty} a_n^{1/\vartheta^n} > 1$. Pick a real
$\varepsilon > 0$ with $1 + \varepsilon < \liminf a_n^{1/\vartheta^n}$; then there
exists $N_0 \in \mathbb{N}$ such that $a_n^{1/\vartheta^n} \ge 1 + \varepsilon$ for
every $n \ge N_0$, equivalently $\log a_n \ge \vartheta^n \log(1 + \varepsilon)$ for
every $n \ge N_0$. For such $n$,
$$a_n^{1/\theta^n} \;=\; \exp\!\bigl(\log a_n / \theta^n\bigr)
\;\ge\; \exp\!\bigl((\vartheta/\theta)^n \log(1+\varepsilon)\bigr).$$
Since $\vartheta/\theta > 1$ and $\log(1+\varepsilon) > 0$, the exponent
$(\vartheta/\theta)^n \log(1+\varepsilon)$ tends to $+\infty$ as $n \to \infty$.
Continuity of $\exp$ and the order-preservation property of $\exp$ on $\mathbb{R}$ give
$\lim_{n\to\infty} a_n^{1/\theta^n} = \infty$. -/)
  (title := /-- From $\liminf > 1$ at a larger exponent to $\lim = \infty$ at a smaller one -/)
  (latexEnv := "lemma")]
lemma liminf_implies_lim_infty (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (θ ϑ : ℝ) (hθ : 1 < θ) (hθϑ : θ < ϑ)
    (hliminf : 1 <
        Filter.liminf (fun n => (a n) ^ ((1 : ℝ) / ϑ ^ n)) Filter.atTop) :
    Filter.Tendsto (fun n => (a n) ^ ((1 : ℝ) / θ ^ n))
      Filter.atTop Filter.atTop := by
  sorry

/-! ## Tier 3 — Case decomposition of the main proposition -/

@[blueprint "lem:prop-erdos1051-case-a"
  (statement := /-- Under the hypotheses of \cref{thm:erdos1051-gen} (a positive integer
$d \ge 1$, a non-negative integer weight tuple $\mathbf{w}=(w_0,\dots,w_{d-1})$ with
$w_{d-1}\ge 1$, a monotonically increasing positive-integer sequence $\{a_n\}$, a
positive-integer sequence $\{b_n\}$, and real numbers $0<\eta<\tau$ satisfying the
polynomial growth and limsup conditions), set $W \coloneqq \max\{w_0,\dots,w_{d-1}\}$,
$D_N \coloneqq \prod_{k=1}^N a_k^W$, and $x_{n+1} \coloneqq \prod_{j=0}^{d-1} a_{n-d+2+j}^{w_j}$.
Take $\alpha \coloneqq (\tau - \eta)/(1+\tau)$, and assume there exists a positive
integer $M$ with $1/M \le \alpha/2$ and infinitely many indices $N$ for which
$x_{N+1} \ge D_N^M$. Then
$$\liminf_{N \to \infty}\, D_N \cdot \Big(S_{\mathbf{w}}(\{a_n\},\{b_n\}) - \sum_{n=1}^{N-d+1} \frac{b_n}{a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}}}\Big) \;\le\; 0.$$ -/)
  (proof := /-- By \cref{lem:integral-weighted-pattern-poly} applied to $x_k = x_{k+d-1}$
and $y_k = y_{k+d-1} = b_{k}$ (for $k \ge 1$), together with the polynomial growth
assumption $x_k \ge k^{1+\tau}$ and $y_k \le k^\eta$, we obtain a finite constant
depending only on $\eta, \tau$ such that for every $N$ large,
$$\sum_{n=N+1}^\infty \frac{y_n}{x_n} \le \frac{C}{x_{N+1}^{\alpha}}.$$
Hence for those infinitely many $N$ with $x_{N+1} \ge D_N^M$,
$$D_N \Big(S_{\mathbf{w}}(\{a_n\},\{b_n\}) - \text{partial}_N\Big) = D_N \sum_{n > N} y_n/x_n \le \frac{D_N \cdot C}{x_{N+1}^\alpha} \le \frac{C \cdot x_{N+1}^{1/M}}{x_{N+1}^\alpha} = C\, x_{N+1}^{1/M - \alpha}.$$
Since $1/M - \alpha \le -\alpha/2 < 0$ and $x_{N+1} \to \infty$ along this subsequence,
the right-hand side tends to $0$. Therefore $\liminf_N D_N(S - \text{partial}_N) \le 0$. -/)
  (title := /-- Case (A): $x_{N+1}$ dominates $D_N^M$ infinitely often -/)
  (latexEnv := "lemma")]
lemma prop_erdos1051_case_a
    (d : ℕ) (hd : 1 ≤ d) (w : ℕ → ℕ) (hwd : 1 ≤ w (d - 1))
    (a b : ℕ → ℕ)
    (ha_pos : ∀ n, 1 ≤ a n) (hb_pos : ∀ n, 1 ≤ b n)
    (ha_mono : Monotone a)
    (η τ : ℝ) (hη_pos : 0 < η) (hητ : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (hx_bound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + τ) ≤ ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ (w j))
    (hlimsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M ≤ Real.log (a n) / (c_w d w) ^ n)
    (M : ℕ) (hMpos : 1 ≤ M) (hM : 2 * (1 + τ) ≤ (M : ℝ) * (τ - η))
    (hcaseA : ∃ᶠ N in Filter.atTop,
      ((∏ k ∈ Finset.Icc 1 N, (a k : ℝ)) ^ ((Finset.range d).sup w)) ^ M ≤
        ∏ j ∈ Finset.range d, (a (N + 2 - d + j) : ℝ) ^ (w j)) :
    Filter.liminf
        (fun N : ℕ =>
          ((∏ k ∈ Finset.Icc 1 N, (a k : ℝ)) ^ ((Finset.range d).sup w)) *
            (S_w d w a b -
              ∑ n ∈ Finset.range (N + 1 - d),
                (b (n + 1) : ℝ) /
                  ∏ j ∈ Finset.range d, (a (n + 1 + j) : ℝ) ^ (w j)))
        Filter.atTop ≤ 0 := by
  sorry_using [integral_weighted_pattern_poly]

@[blueprint "lem:prop-erdos1051-case-b"
  (statement := /-- Under the hypotheses of \cref{thm:erdos1051-gen}, set
$c \coloneqq c_{\mathbf{w}}$ and $\mu_n \coloneqq \log a_n / c^n$, and assume further
the universal exponential lower bound $a_n \ge e^n$ for every $n \ge 1$. Let
$\mathcal{P}$ be the Borel peak set associated with $\delta_n = 1/n^2$ and $\{\mu_n\}$
as in \cref{lem:borel-peak}. Then
$$\liminf_{N \to \infty}\, D_N \cdot \Big(S_{\mathbf{w}}(\{a_n\},\{b_n\}) - \sum_{n=1}^{N-d+1} \frac{b_n}{a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}}}\Big) \;\le\; 0,$$
in fact $D_N(S - \text{partial}_N) \to 0$ along $N \in \mathcal{P}$. -/)
  (proof := /-- Fix a large $N \in \mathcal{P}$. Because $x_n \ge a_n^{w_{d-1}} \ge a_n \ge e^n$
for every $n$, \cref{lem:integral-weighted-pattern-exp} applied with $Q = N + 1$ gives
$$\sum_{n > N} y_n / x_n \;\ll\; \frac{(\log x_{N+1})^{1+\eta}}{x_{N+1}}.$$
Applying \cref{lem:local-peak} with $P = 1$ and $Q = N$ (the hypothesis of which follows
from $N \in \mathcal{P}$), we obtain $D_N / x_{N+1} \le a_{N+1}^{-1/(N^2+1)}$. Combining,
$$\log(D_N r_N) \le -\log a_{N+1}/(N^2+1) + (1+\eta)\log\log x_{N+1} + O(1).$$
Since $x_{N+1} \le a_{N+1}^{\sum_i w_i}$ and $\log a_{N+1} = c^{N+1}\mu_{N+1}$, the second
term is $O(N + \log\mu_{N+1})$, so
$$\log(D_N r_N) \le -c^{N+1}\mu_{N+1}/(N^2+1) + O(N) + O(\log \mu_{N+1}),$$
which tends to $-\infty$ along $N \in \mathcal{P}$ because $c > 1$ (by \cref{lem:c-w-property})
and $\mu_{N+1} \to \infty$ along $\mathcal{P}$. Thus $D_N r_N \to 0$. -/)
  (title := /-- Case (B): universal exponential lower bound $a_n \ge e^n$ -/)
  (latexEnv := "lemma")]
lemma prop_erdos1051_case_b
    (d : ℕ) (hd : 1 ≤ d) (w : ℕ → ℕ) (hwd : 1 ≤ w (d - 1))
    (a b : ℕ → ℕ)
    (ha_pos : ∀ n, 1 ≤ a n) (hb_pos : ∀ n, 1 ≤ b n)
    (ha_mono : Monotone a)
    (η τ : ℝ) (hη_pos : 0 < η) (hητ : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (hx_bound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + τ) ≤ ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ (w j))
    (hlimsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M ≤ Real.log (a n) / (c_w d w) ^ n)
    (hcaseB : ∀ n : ℕ, 1 ≤ n → Real.exp (n : ℝ) ≤ (a n : ℝ)) :
    Filter.liminf
        (fun N : ℕ =>
          ((∏ k ∈ Finset.Icc 1 N, (a k : ℝ)) ^ ((Finset.range d).sup w)) *
            (S_w d w a b -
              ∑ n ∈ Finset.range (N + 1 - d),
                (b (n + 1) : ℝ) /
                  ∏ j ∈ Finset.range d, (a (n + 1 + j) : ℝ) ^ (w j)))
        Filter.atTop ≤ 0 := by
  sorry_using [c_w_property, integral_weighted_pattern_exp, local_peak]

@[blueprint "lem:prop-erdos1051-case-c"
  (statement := /-- Under the hypotheses of \cref{thm:erdos1051-gen}, set
$c \coloneqq c_{\mathbf{w}}$, $\alpha \coloneqq (\tau-\eta)/(1+\tau)$, and
$M \coloneqq \lceil 2/\alpha \rceil$. Assume further that neither case (A) nor case (B) holds,
i.e.,
\begin{enumerate}
\item $x_{n+1} < D_n^M$ for every sufficiently large $n$; and
\item $a_n < e^n$ for infinitely many $n \in \mathbb{N}$.
\end{enumerate}
Then
$$\liminf_{N \to \infty}\, D_N \cdot \Big(S_{\mathbf{w}}(\{a_n\},\{b_n\}) - \sum_{n=1}^{N-d+1} \frac{b_n}{a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}}}\Big) \;\le\; 0.$$ -/)
  (proof := /-- Set the constant
$A \coloneqq \max\{MW + 1, \prod_{n=1}^\infty (1 + 1/n^2), W \sup_{x \ge 1} x^2 / c^x\}$,
which is finite by summability and $c > 1$ (\cref{lem:c-w-property}).

Iterating $D_{n+1} \le D_n^{MW+1}$ (which follows from $a_{n+1} \le x_{n+1} < D_n^M$)
gives $D_{n+k} \le D_n^{A^k}$ for large $n$ and all $k \ge 1$.

For $R$ in the Borel peak set $\mathcal{P}$ with $c^{R+1} > R+1$ and $\mu_{R+1} > 1$, we
have $a_{R+1} > e^{R+1}$. Letting $P = P(R)$ be the largest index $< R$ with $a_P < e^P$
(which exists by hypothesis (ii)), we have $a_n \ge e^n$ for all $n \in [P+1, R+1]$, and
$D_P \le e^{P^2 W}$. Combined with the iteration bound,
$$\mu_{P+k} \le A^{k+1}\quad(k \ge 1),$$
which, applied at $k = R - P + 1$ via $\mu_{R+1} \to \infty$, forces $R - P \to \infty$.

Within $[P+d, R]$ define the local peak set
$\mathcal{P}^\ast \coloneqq \{m : \mu_{m+1} > 1 \text{ and } \mu_{m+1} > (1 + \delta_m)\max_{P \le k \le m}\mu_k\}$.
Since $R \in \mathcal{P}^\ast$, choose $Q = Q(R)$ as its smallest element. By minimality
and the bound on $\mu_{P+d+\ell}$ via $(1+\delta)$-iteration,
$$\max_{P \le k \le Q} \mu_k \le A^{d+2},\quad \mu_{Q+1} > (1 + \delta_Q)\max_{P \le k \le Q}\mu_k,\quad \mu_{Q+1} > 1.$$

Split $D_Q r_Q = \Sigma_1(R) + \Sigma_2(R)$ where $\Sigma_1(R) = D_Q \sum_{k=Q+1}^R y_k/x_k$
and $\Sigma_2(R) = D_Q \sum_{k > R} y_k / x_k$.

\emph{Estimating $\Sigma_1$.} Since $a_n \ge e^n$ on $[P+1, R+1]$, apply
\cref{lem:integral-weighted-pattern-exp}, giving
$\Sigma_1(R) \ll D_Q (\log x_{Q+1})^{1+\eta}/x_{Q+1}$. The peak property at $Q$ lets us
invoke \cref{lem:local-peak}, and combining with $\log D_P \le P^2 W$ gives
$\log(D_Q/x_{Q+1}) \le -c^{Q+1}\mu_{Q+1}/(Q^2+1) + P^2 W$. Together with
$\log\log x_{Q+1} = O(Q)$, we conclude $\log \Sigma_1(R) \le -c^{Q+1}/(Q^2+1) + O(Q^2) \to -\infty$.

\emph{Estimating $\Sigma_2$.} Here only the polynomial growth bound applies, so
\cref{lem:integral-weighted-pattern-poly} gives $\sum_{k > R} y_k/x_k \ll 1/x_{R+1}^\alpha$.
Using $\log D_Q \le O(c^R) + P^2 W = O(c^R)$ and $\log x_{R+1} \ge c^{R+1}\mu_{R+1}$,
$$\log \Sigma_2(R) \le c^{R+1}(-\alpha \mu_{R+1} + O(1)) \to -\infty.$$

Hence $D_{Q(R)} r_{Q(R)} \to 0$ as $R \to \infty$ along $\mathcal{P}$, so the $\liminf$
of $D_N r_N$ is at most $0$. -/)
  (title := /-- Case (C): neither (A) nor (B); combined-peak argument -/)
  (latexEnv := "lemma")]
lemma prop_erdos1051_case_c
    (d : ℕ) (hd : 1 ≤ d) (w : ℕ → ℕ) (hwd : 1 ≤ w (d - 1))
    (a b : ℕ → ℕ)
    (ha_pos : ∀ n, 1 ≤ a n) (hb_pos : ∀ n, 1 ≤ b n)
    (ha_mono : Monotone a)
    (η τ : ℝ) (hη_pos : 0 < η) (hητ : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (hx_bound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + τ) ≤ ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ (w j))
    (hlimsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M ≤ Real.log (a n) / (c_w d w) ^ n)
    (M : ℕ) (hMpos : 1 ≤ M) (hM : 2 * (1 + τ) ≤ (M : ℝ) * (τ - η))
    (hnotA : ∀ᶠ N in Filter.atTop,
      ∏ j ∈ Finset.range d, (a (N + 2 - d + j) : ℝ) ^ (w j) <
        ((∏ k ∈ Finset.Icc 1 N, (a k : ℝ)) ^ ((Finset.range d).sup w)) ^ M)
    (hnotB : {n : ℕ | (a n : ℝ) < Real.exp (n : ℝ)}.Infinite) :
    Filter.liminf
        (fun N : ℕ =>
          ((∏ k ∈ Finset.Icc 1 N, (a k : ℝ)) ^ ((Finset.range d).sup w)) *
            (S_w d w a b -
              ∑ n ∈ Finset.range (N + 1 - d),
                (b (n + 1) : ℝ) /
                  ∏ j ∈ Finset.range d, (a (n + 1 + j) : ℝ) ^ (w j)))
        Filter.atTop ≤ 0 := by
  sorry_using [c_w_property, integral_weighted_pattern_poly, integral_weighted_pattern_exp, local_peak]

@[blueprint "lem:prop-erdos1051"
  (statement := /-- Under the hypotheses of \cref{thm:erdos1051-gen}, set
$W \coloneqq \max\{w_0,\dots,w_{d-1}\}$, $D_N \coloneqq \prod_{k=1}^N a_k^W$. Then
$$\liminf_{N \to \infty}\, D_N \cdot \Big(S_{\mathbf{w}}(\{a_n\},\{b_n\}) - \sum_{n=1}^{N-d+1} \frac{b_n}{a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}}}\Big) \;\le\; 0.$$ -/)
  (proof := /-- Set $c \coloneqq c_{\mathbf{w}}$, $\mu_n \coloneqq \log a_n / c^n$,
$\delta_n \coloneqq 1/n^2$. Apply \cref{lem:borel-peak} to $\{\delta_n\}, \{\mu_n\}$:
$\sum_n 1/n^2 < \infty$ and the limsup hypothesis $\limsup \mu_n = \infty$ provide an
infinite Borel peak set $\mathcal{P}$. Take
$\alpha \coloneqq (\tau-\eta)/(1+\tau) > 0$ and $M \coloneqq \lceil 2/\alpha \rceil$, so
$1/M \le \alpha/2$.

If there exist infinitely many $N$ with $x_{N+1} \ge D_N^M$, apply
\cref{lem:prop-erdos1051-case-a}.

If $a_n \ge e^n$ for every $n$, apply \cref{lem:prop-erdos1051-case-b}.

Otherwise, $x_{n+1} < D_n^M$ for all sufficiently large $n$ and $a_n < e^n$ for
infinitely many $n$; apply \cref{lem:prop-erdos1051-case-c}.

In every case the $\liminf$ is at most $0$. -/)
  (title := /-- Main proposition: the $\liminf$ of $D_N r_N$ vanishes -/)
  (latexEnv := "lemma")]
lemma prop_erdos1051
    (d : ℕ) (hd : 1 ≤ d) (w : ℕ → ℕ) (hwd : 1 ≤ w (d - 1))
    (a b : ℕ → ℕ)
    (ha_pos : ∀ n, 1 ≤ a n) (hb_pos : ∀ n, 1 ≤ b n)
    (ha_mono : Monotone a)
    (η τ : ℝ) (hη_pos : 0 < η) (hητ : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (hx_bound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + τ) ≤ ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ (w j))
    (hlimsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M ≤ Real.log (a n) / (c_w d w) ^ n) :
    Filter.liminf
        (fun N : ℕ =>
          ((∏ k ∈ Finset.Icc 1 N, (a k : ℝ)) ^ ((Finset.range d).sup w)) *
            (S_w d w a b -
              ∑ n ∈ Finset.range (N + 1 - d),
                (b (n + 1) : ℝ) /
                  ∏ j ∈ Finset.range d, (a (n + 1 + j) : ℝ) ^ (w j)))
        Filter.atTop ≤ 0 := by
  sorry_using [borel_peak, prop_erdos1051_case_a, prop_erdos1051_case_b, prop_erdos1051_case_c]

/-! ## Tier 4 — Negative result infrastructure -/

@[blueprint "lem:negative-intervals"
  (statement := /-- Fix a positive integer $d$ and a non-negative integer weight tuple
$\mathbf{w}=(w_0,\dots,w_{d-1})$ with $w_{d-1} \ge 1$. Let $\{\beta_n\}_{n=1}^\infty$ and
$\{\gamma_n\}_{n=1}^\infty$ be monotonically increasing sequences of positive integers
with $\beta_n \le \gamma_n$ for every $n \in \mathbb{N}$, satisfying
\begin{align*}
\sum_{n=1}^\infty \frac{1}{\beta_n^{w_0} \beta_{n+1}^{w_1} \cdots \beta_{n+d-1}^{w_{d-1}}} &< \infty,\\
\lim_{n\to\infty} \frac{\beta_n}{\gamma_n} &= 0,\quad\text{and}\\
\lim_{n\to\infty} \Bigl(\frac{\beta_n}{\gamma_{n+1}}\Bigr)^{w_0}\cdots \Bigl(\frac{\beta_{n+d-2}}{\gamma_{n+d-1}}\Bigr)^{w_{d-2}} \Bigl(\frac{\beta_{n+d-1}}{\beta_{n+d}}\Bigr)^{w_{d-1}} \beta_{n+d-1} &= \infty.
\end{align*}
Then the set of infinite sums
$$\bigl\{\, S_{\mathbf{w}}(\{a_n\}, \{1\}_{n=1}^\infty) \,:\, (\forall n)\,a_n \in [\beta_n, \gamma_n]\cap \mathbb{N}\,\bigr\}$$
is a finite union of non-degenerate closed bounded intervals. In particular it contains
a rational number. -/)
  (proof := /-- Write $J_n \coloneqq [\beta_n,\gamma_n] \cap \mathbb{N}$ for each $n$. We
show that there exists $M \in \mathbb{N}$ such that, for all $N \ge M$ and all choices
$a_n \in J_n$ $(1 \le n \le N)$, the closed interval
$$I(a_1,\dots,a_N) \coloneqq [S(a_1,\dots,a_N,\gamma_{N+1},\gamma_{N+2},\dots),\, S(a_1,\dots,a_N,\beta_{N+1},\beta_{N+2},\dots)]$$
equals the union over $a_{N+1} \in J_{N+1}$ of $I(a_1,\dots,a_N,a_{N+1})$. It then follows
that the displayed set of infinite sums equals the union of the $I(a_1,\dots,a_M)$ over
the finitely many choices, which is a finite union of closed bounded intervals. Since
$\sum 1/\beta_n^{w_0}\cdots \beta_{n+d-1}^{w_{d-1}} < \infty$, the interval lengths shrink
to $0$, so each $I(a_1,\dots,a_M)$ is non-degenerate iff the supremum-infimum difference
is strictly positive, which holds because of the interval-covering recursion; therefore
each interval contains a rational.

To establish the covering equality, it suffices to show, for all sufficiently large $N$
and $a_n \in J_n$ $(1 \le n \le N+1)$ with $a_{N+1} \ne \gamma_{N+1}$,
$$S(a_1,\dots,a_N,a_{N+1},\gamma_{N+2},\dots) \;\le\; S(a_1,\dots,a_N,a_{N+1}+1,\beta_{N+2},\dots).$$
Rearranging and using the elementary limit $\lim_{x\to\infty} x(1 - (x/(x+1))^{w_{d-1}}) = w_{d-1}$
together with $\beta_{N+2}/\gamma_{N+2} \to 0$, the desired inequality reduces to
$$\Bigl(\frac{a_{N-d+2}}{a_{N-d+3}}\Bigr)^{w_0}\cdots \Bigl(\frac{a_N}{a_{N+1}}\Bigr)^{w_{d-2}} \Bigl(\frac{a_{N+1}}{\beta_{N+2}}\Bigr)^{w_{d-1}} a_{N+1} \;\ge\; (\text{bounded function of $\mathbf{w}$ only}),$$
whose left-hand side is bounded below by the quantity in the third hypothesis,
converging to $\infty$. Thus the inequality holds for all sufficiently large $N$. -/)
  (title := /-- Non-constructive interval-covering lemma -/)
  (latexEnv := "lemma")]
lemma negative_intervals (d : ℕ) (hd : 1 ≤ d) (w : ℕ → ℕ) (hwd : 1 ≤ w (d - 1))
    (β γ : ℕ → ℕ)
    (hβ_pos : ∀ n, 1 ≤ β n) (hγ_pos : ∀ n, 1 ≤ γ n)
    (hβ_mono : Monotone β) (hγ_mono : Monotone γ)
    (hβγ : ∀ n, β n ≤ γ n)
    (hβ_sum : Summable (fun n : ℕ =>
      (1 : ℝ) / ∏ j ∈ Finset.range d, (β (n + 1 + j) : ℝ) ^ (w j)))
    (hβγ_lim : Filter.Tendsto (fun n => (β n : ℝ) / (γ n : ℝ)) Filter.atTop (nhds 0))
    (hprod_lim : Filter.Tendsto
      (fun n : ℕ =>
        (β (n + d - 1) : ℝ) *
          (∏ j ∈ Finset.range (d - 1),
            ((β (n + j) : ℝ) / (γ (n + 1 + j) : ℝ)) ^ (w j)) *
          ((β (n + d - 1) : ℝ) / (β (n + d) : ℝ)) ^ (w (d - 1)))
      Filter.atTop Filter.atTop) :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ n → β n ≤ a n ∧ a n ≤ γ n) ∧
      ¬ Irrational (S_w d w a (fun _ => 1)) := by
  sorry

@[blueprint "lem:construction-general"
  (statement := /-- Fix a positive integer $d$ and a non-negative integer weight tuple
$\mathbf{w}=(w_0,\dots,w_{d-1})$ with $w_{d-1} \ge 1$. For every real $C \in (1, \infty)$
there exists a strictly increasing sequence $\{a_n\}_{n=1}^\infty$ of positive integers
such that
$$\lim_{n\to\infty} a_n^{1/\tilde{c}_{\mathbf{w}}^{\,n}} \;=\; C \qquad\text{and}\qquad S_{\mathbf{w}}(\{a_n\},\{1\}_{n=1}^\infty) \in \mathbb{Q}.$$ -/)
  (proof := /-- Write $c \coloneqq \tilde{c}_{\mathbf{w}}$, which satisfies
$(c-1)\sum_{j=0}^{d-1} w_j c^j - c^{d-1} = 0$ by \cref{lem:tilde-c-w-property}. Define
$\beta_n \coloneqq \lfloor C^{c^n + n^2 + 1} \rfloor$ and
$\gamma_n \coloneqq \lfloor C^{c^n + n^2 + n} \rfloor$. Then $\beta_n, \gamma_n$ are
monotonically increasing positive integers with $\beta_n \le \gamma_n$. The summability
$\sum 1/\beta_n^{w_0}\cdots \beta_{n+d-1}^{w_{d-1}} < \infty$ follows from the super-polynomial
growth of $\beta_n$. The ratio $\beta_n/\gamma_n = C^{1 + O(n) - n}$ tends to $0$. Finally,
the third hypothesis reduces to
$$\lim_{n\to\infty} C^{\sum_j w_j (c^{n+j} - c^{n+j+1}) + c^{n+d-1} + n^2 + O(n)}
\;=\; \lim_{n\to\infty} C^{n^2 + O(n)} \;=\; \infty,$$
using the defining equation of $c = \tilde{c}_{\mathbf{w}}$ to cancel the exponential
terms. \cref{lem:negative-intervals} now produces a sequence $\{a_n\}$ with
$\beta_n \le a_n \le \gamma_n$ and rational sum.

The growth $\lim a_n^{1/\tilde{c}_{\mathbf{w}}^n} = C$ follows since $\log a_n = c^n \log C + O(n^2)$,
hence $a_n^{1/c^n} = C \cdot C^{O(n^2)/c^n} \to C$. A minor issue is that $\{a_n\}$ need
only be monotonically increasing; modifying finitely many early terms (say, setting
$a_n \coloneqq n$ for small $n$) does not alter the rationality of the sum, and the
double-exponential growth of $\beta_n$ leaves room to make the resulting sequence
strictly increasing. -/)
  (title := /-- Negative result: construction of a rational-sum sequence -/)
  (latexEnv := "lemma")]
lemma construction_general (d : ℕ) (hd : 1 ≤ d) (w : ℕ → ℕ) (hwd : 1 ≤ w (d - 1))
    (C : ℝ) (hC : 1 < C) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 1 ≤ a n) ∧
      Filter.Tendsto (fun n => (a n : ℝ) ^ ((1 : ℝ) / (tilde_c_w d w) ^ n))
        Filter.atTop (nhds C) ∧
      ¬ Irrational (S_w d w a (fun _ => 1)) := by
  sorry_using [negative_intervals, tilde_c_w_property]

/-! ## Tier 5 — Target theorems -/

@[blueprint "thm:erdos1051-gen"
  (statement := /-- Fix a positive integer $d$ and a tuple $\mathbf{w}=(w_0,\dots,w_{d-1})$
of non-negative integers with $w_{d-1} \ge 1$. Let $\{a_n\}_{n=1}^\infty$ be a
monotonically increasing (i.e., non-decreasing) sequence of positive integers, and let
$\{b_n\}_{n=1}^\infty$ be a sequence of positive integers. Assume there exist real
numbers $0 < \eta < \tau$ such that
$$b_n \le n^\eta\quad\text{and}\quad a_n^{w_0} a_{n+1}^{w_1}\cdots a_{n+d-1}^{w_{d-1}} \ge n^{1+\tau}$$
for every $n \ge 1$, and that
$$\limsup_{n\to\infty} a_n^{1/c_{\mathbf{w}}^{\,n}} \;=\; \infty.$$
Then the infinite sum
$$S_{\mathbf{w}}(\{a_n\},\{b_n\}) \;=\; \sum_{n=1}^\infty \frac{b_n}{a_n^{w_0} a_{n+1}^{w_1}\cdots a_{n+d-1}^{w_{d-1}}}$$
is an irrational real number. -/)
  (proof := /-- Set $W \coloneqq \max\{w_0,\dots,w_{d-1}\}$, define
$D_N \coloneqq \prod_{k=1}^N a_k^W$, and let
$\text{partial}_N \coloneqq \sum_{n=1}^{N-d+1} b_n/(a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}})$
be the truncated sum (which is $0$ when $N < d-1$). Each denominator
$a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}}$ for $1 \le n \le N - d + 1$ divides $D_N$, so
$D_N \cdot \text{partial}_N \in \mathbb{Z}$. Hence the hypotheses of
\cref{lem:mahler-criterion} are satisfied with $z_n$ the $n$-th term of the series (viewed as a
non-negative rational). Moreover \cref{lem:prop-erdos1051} yields
$\liminf_{N\to\infty} D_N \big(S_{\mathbf{w}}(\{a_n\},\{b_n\}) - \text{partial}_N\big) \le 0$.
Apply \cref{lem:mahler-criterion} to conclude that $S_{\mathbf{w}}(\{a_n\},\{b_n\})$ is irrational. -/)
  (title := /-- Theorem 1.2 (generalization): irrationality under the $P_{\mathbf{w}}$-growth condition -/)
  (latexEnv := "theorem")]
theorem erdos1051_gen (d : ℕ) (hd : 1 ≤ d) (w : ℕ → ℕ) (hwd : 1 ≤ w (d - 1))
    (a b : ℕ → ℕ)
    (ha_pos : ∀ n, 1 ≤ a n) (hb_pos : ∀ n, 1 ≤ b n)
    (ha_mono : Monotone a)
    (η τ : ℝ) (hη_pos : 0 < η) (hητ : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (hx_bound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + τ) ≤ ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ (w j))
    (hlimsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M ≤ Real.log (a n) / (c_w d w) ^ n) :
    Irrational (S_w d w a b) := by
  sorry_using [mahler_criterion, prop_erdos1051]

@[blueprint "thm:erdos1051-sharp-T1"
  (statement := /-- Fix a positive integer $d$, and let $\psi_d > 1$ be the unique
positive solution to $\psi^d = \psi^{d-1} + 1$. If $\{a_n\}_{n=1}^\infty$ is a
monotonically increasing (i.e., non-decreasing) sequence of positive integers with
$$\lim_{n\to\infty} a_n^{1/\psi_d^{\,n}} \;=\; \infty,$$
then
$$\sum_{n=1}^\infty \frac{1}{a_n a_{n+1} \cdots a_{n+d-1}}$$
is an irrational number. -/)
  (proof := /-- Apply \cref{thm:erdos1051-gen} with $b_n \equiv 1$ and the all-ones
weight tuple $\mathbf{w} = (1,1,\dots,1)$ of length $d$ (so $w_{d-1} = 1 \ge 1$ and
$W = 1$). For this weight tuple, $P_{\mathbf{w}}(x) = x^d - x^{d-1} - 1$, whence
$c_{\mathbf{w}} = \psi_d$ by definition.

Since $\{a_n\}$ is a monotonically increasing integer sequence with
$\lim a_n^{1/\psi_d^n} = \infty$, in particular $a_n \to \infty$, and being integer-valued
and monotonically increasing with an unbounded subsequence implies $a_n \ge n$ for all
$n \ge 1$ (inductively: $a_1 \ge 1$ and $a_{n+1} \ge a_n + 1 \ge n + 1$ whenever the
sequence strictly increases, which must occur at least $n-1$ times by index $n$ given
unbounded growth). Hence
$a_n a_{n+1}\cdots a_{n+d-1} \ge n^d \ge n^2$ for every $n \ge 1$ (using $d \ge 1$ and
$n^d \ge n^2$ for $d \ge 2$; for $d = 1$ we still have $a_n \ge n$). Take $\eta \coloneqq 1/2$
and $\tau \coloneqq 1$, so $b_n = 1 \le n^\eta$ and the polynomial growth hypothesis
holds. The limsup hypothesis follows from the assumed limit (which is stronger).
\cref{thm:erdos1051-gen} now yields the irrationality. -/)
  (title := /-- Theorem 1.1 Part (T1): irrationality under $\lim a_n^{1/\psi^n} = \infty$ -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_T1 (d : ℕ) (hd : 1 ≤ d)
    (a : ℕ → ℕ) (ha_pos : ∀ n, 1 ≤ a n) (ha_mono : Monotone a)
    (hlim : Filter.Tendsto (fun n => (a n : ℝ) ^ ((1 : ℝ) / (psi_d d) ^ n))
              Filter.atTop Filter.atTop) :
    Irrational (S_w d (fun _ => 1) a (fun _ => 1)) := by
  sorry_using [erdos1051_gen]

@[blueprint "thm:erdos1051-sharp-T2"
  (statement := /-- Fix a positive integer $d$ and let $\psi_d > 1$ be the unique
positive solution to $\psi^d = \psi^{d-1} + 1$. For every real $C \in (1, \infty)$ there
exists a strictly increasing sequence $\{a_n\}_{n=1}^\infty$ of positive integers
satisfying $\lim_{n\to\infty} a_n^{1/\psi_d^{\,n}} = C$ such that the infinite sum
$$\sum_{n=1}^\infty \frac{1}{a_n a_{n+1}\cdots a_{n+d-1}}$$
is a rational number. -/)
  (proof := /-- Apply \cref{lem:construction-general} with the all-ones weight tuple
$\mathbf{w} = (1,1,\dots,1)$ of length $d$. For this weight tuple,
$\widetilde{P}_{\mathbf{w}}(x) = P_{\mathbf{w}}(x) = x^d - x^{d-1} - 1$, so
$\tilde{c}_{\mathbf{w}} = c_{\mathbf{w}} = \psi_d$. The lemma produces a strictly
increasing integer sequence $\{a_n\}$ with $\lim a_n^{1/\psi_d^n} = C$ and rational
sum. Since $w_j = 1$ for every $j$, the sum $S_{\mathbf{w}}(\{a_n\}, \{1\}_{n=1}^\infty)$
specializes to $\sum_{n=1}^\infty 1/(a_n a_{n+1}\cdots a_{n+d-1})$. -/)
  (title := /-- Theorem 1.1 Part (T2): sharpness via an explicit rational-sum sequence -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_T2 (d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 1 < C) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 1 ≤ a n) ∧
      Filter.Tendsto (fun n => (a n : ℝ) ^ ((1 : ℝ) / (psi_d d) ^ n))
        Filter.atTop (nhds C) ∧
      ¬ Irrational (S_w d (fun _ => 1) a (fun _ => 1)) := by
  sorry_using [construction_general]

@[blueprint "thm:erdos1051-question"
  (statement := /-- (Affirmative answer to the Erdős–Graham Question 1051.) Let
$\{a_n\}_{n=1}^\infty$ be a strictly increasing sequence of positive integers such that
$$\liminf_{n\to\infty} a_n^{1/2^n} \;>\; 1.$$
Then the series
$$\sum_{n=1}^\infty \frac{1}{a_n a_{n+1}}$$
is an irrational number. -/)
  (proof := /-- Set $d \coloneqq 2$. By \cref{thm:erdos1051-sharp-T1}, it suffices to
prove $\lim_{n\to\infty} a_n^{1/\psi_2^n} = \infty$, where $\psi_2 > 1$ is the unique
positive solution of $\psi^2 = \psi + 1$, i.e., $\psi_2$ is the golden ratio
$\phi = (1 + \sqrt{5})/2$. Since $\phi < 2$, apply \cref{lem:liminf-implies-lim-infty}
with $\theta \coloneqq \phi$ and $\vartheta \coloneqq 2$: the hypothesis
$\liminf a_n^{1/2^n} > 1$ yields $\lim a_n^{1/\phi^n} = \infty$.
\cref{thm:erdos1051-sharp-T1} with $d = 2$ now yields that
$\sum_{n=1}^\infty 1/(a_n a_{n+1})$ is irrational. Since a strictly increasing sequence
is in particular monotonically increasing, the hypotheses of \cref{thm:erdos1051-sharp-T1}
are satisfied. -/)
  (title := /-- The Erdős–Graham Question 1051: irrationality under $\liminf a_n^{1/2^n} > 1$ -/)
  (latexEnv := "theorem")]
theorem erdos1051_question
    (a : ℕ → ℕ) (ha_pos : ∀ n, 1 ≤ a n) (ha_mono : StrictMono a)
    (hliminf : 1 <
        Filter.liminf (fun n => (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) Filter.atTop) :
    Irrational (∑' n : ℕ, (1 : ℝ) / ((a (n + 1) : ℝ) * (a (n + 2) : ℝ))) := by
  sorry_using [erdos1051_sharp_T1, liminf_implies_lim_infty]
