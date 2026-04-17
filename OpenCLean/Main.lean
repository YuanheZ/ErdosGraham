import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 0

/-!
# Blueprint: Irrationality of rapidly converging series
## A problem of Erdős and Graham

This file is the LeanArchitect blueprint for the four statements of the paper
"Irrationality of rapidly converging series: A problem of Erdős and Graham".
The target results are:

* `erdos1051_question`: the original Erdős–Graham Question 1051.
* `erdos1051_sharp_T1`: Theorem 1 Part 1 (irrationality at the sharp growth rate).
* `erdos1051_sharp_T2`: Theorem 1 Part 2 (existence of rational sums at that rate).
* `erdos1051_gen`: The general irrationality theorem (Theorem 2).

### Indexing conventions

In what follows, every sequence is a function `ℕ → ℕ`.  Under the identification
`a n ↔ a_{n+1}^{\mathrm{paper}}`, Lean's zero-indexed sum `∑' n : ℕ, ·` corresponds
to the paper's one-indexed sum `∑_{n=1}^∞ ·`, while paper-level bounds of the form
`a_n ≥ n^{1+τ}` (valid for `n ≥ 1`) are translated into Lean as `a n ≥ (n+1)^{1+τ}`
valid for every `n : ℕ`.  Asymptotic conditions such as `limsup a_n^{1/c^n} = ∞`
are shift-invariant and are stated in the clean form with the Lean index.
-/

/-! ## Core definitions -/

@[blueprint "def:weighted-prod-real"
  (statement := /-- Let $d \in \mathbb{N}$, and fix weights $w : \mathbb{N} \to \mathbb{N}$
    and a positive integer sequence $a : \mathbb{N} \to \mathbb{N}$.  For an index
    $n \in \mathbb{N}$, define the weighted product of $d$ consecutive terms of $a$
    starting at $n$ as
    \[ \mathrm{wp}_{d, \mathbf{w}}(a, n) \coloneq \prod_{j=0}^{d-1} a_{n+j}^{w_j} \in \mathbb{R}. \]
    We work in $\mathbb{R}$ throughout so that the subsequent series and inequalities
    are expressed uniformly. -/)
  (title := /-- Weighted product $\mathrm{wp}_{d, \mathbf{w}}(a, n)$ -/)
  (latexEnv := "definition")]
noncomputable def weighted_prod_real
    (d : ℕ) (w : ℕ → ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d, ((a (n + j) : ℝ)) ^ (w j)

@[blueprint "def:weighted-series"
  (statement := /-- Let $d \in \mathbb{N}$, and fix weights $w : \mathbb{N} \to \mathbb{N}$
    and positive integer sequences $a, b : \mathbb{N} \to \mathbb{N}$.  Define the
    \emph{weighted Erd\H{o}s--Graham series}
    \[ S_{\mathbf{w}}(a, b) \coloneq \sum_{n=0}^\infty
         \frac{b_n}{\prod_{j=0}^{d-1} a_{n+j}^{w_j}} \in \mathbb{R}, \]
    that is, the unordered sum of the reciprocals of the weighted products
    $\mathrm{wp}_{d,\mathbf{w}}(a, \cdot)$ (\cref{def:weighted-prod-real})
    weighted by the numerators $b_n$.  Under the indexing convention of this
    file, this corresponds to the paper's series
    $\sum_{n=1}^\infty b_n / (a_n^{w_0} a_{n+1}^{w_1} \cdots a_{n+d-1}^{w_{d-1}})$. -/)
  (title := /-- Weighted Erd\H{o}s--Graham series $S_{\mathbf{w}}(a,b)$ -/)
  (latexEnv := "definition")]
noncomputable def weighted_series
    (d : ℕ) (w : ℕ → ℕ) (a b : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (b n : ℝ) / weighted_prod_real d w a n

@[blueprint "def:char-polynomial"
  (statement := /-- Let $d \in \mathbb{N}$ and $w : \mathbb{N} \to \mathbb{N}$.
    Set $W \coloneq \max_{0 \le j < d} w_j$, with the convention $W = 0$ when $d = 0$.
    Define the \emph{characteristic polynomial} of $(d, \mathbf{w})$ evaluated at
    $x \in \mathbb{R}$ by
    \[ P_{\mathbf{w}}(x) \coloneq (x - 1) \sum_{j=0}^{d-1} w_j\, x^j - W\, x^{d-1}. \]
    The asymptotic rate controlling the irrationality results is the unique positive
    root $c_{\mathbf{w}}$ of $P_{\mathbf{w}}$ lying in $(1, \infty)$. -/)
  (title := /-- Characteristic polynomial $P_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def char_polynomial
    (d : ℕ) (w : ℕ → ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * x ^ j)
    - (((Finset.range d).sup w : ℕ) : ℝ) * x ^ (d - 1)

/-! ## Irrationality criterion (Mahler) -/

@[blueprint "lem:mahler-irrationality-criterion"
  (statement := /-- Let $\{z_n\}_{n=0}^\infty$ be a sequence of nonnegative rational numbers
    such that $(z_n)_{n \in \mathbb{N}}$ (viewed in $\mathbb{R}$) is summable with sum
    $S \coloneq \sum_{n=0}^\infty z_n$, and $z_n > 0$ for infinitely many $n$.  Let
    $\{D_N\}_{N=0}^\infty$ be a sequence of positive integers such that
    $D_N \cdot \sum_{n=0}^{N-1} z_n$ is an integer for every $N \in \mathbb{N}$.  If for every
    $\varepsilon > 0$, the inequality
    \[ D_N \Bigl( S - \sum_{n=0}^{N-1} z_n \Bigr) < \varepsilon \]
    holds for infinitely many $N \in \mathbb{N}$, then $S$ is irrational. -/)
  (proof := /-- Suppose towards contradiction that $S = p / q$ in lowest terms for some
    integers $p, q$ with $q > 0$.  For each $N$, the number
    $D_N (S - \sum_{n=0}^{N-1} z_n)$ is a difference of rationals whose denominators
    both divide $q$ (for the first summand, by definition of $q$; for the second, by the
    integrality hypothesis applied to $D_N \sum_{n=0}^{N-1} z_n$).  Hence it is a
    rational with denominator dividing $q$.  Because $z_n > 0$ for infinitely many $n$,
    the tail $S - \sum_{n=0}^{N-1} z_n$ is strictly positive for every $N$, whence
    $D_N (S - \sum_{n=0}^{N-1} z_n)$ is a positive rational with denominator dividing $q$,
    so its value is at least $1/q$.  This contradicts the hypothesis that
    $D_N (S - \sum_{n=0}^{N-1} z_n) < 1/(2q)$ for infinitely many $N$, proving that $S$ is
    irrational. -/)
  (title := /-- Mahler's irrationality criterion -/)
  (latexEnv := "lemma")]
lemma mahler_irrationality_criterion
    (z : ℕ → ℚ) (hz_nonneg : ∀ n, 0 ≤ z n)
    (hz_summable : Summable (fun n => (z n : ℝ)))
    (hz_pos_freq : ∃ᶠ n in Filter.atTop, 0 < z n)
    (D : ℕ → ℤ) (hD_pos : ∀ N, 0 < D N)
    (hD_integer : ∀ N, ∃ k : ℤ,
      (D N : ℚ) * (∑ n ∈ Finset.range N, z n) = (k : ℚ))
    (h_liminf_zero :
       ∀ ε : ℝ, 0 < ε →
         ∃ᶠ N in Filter.atTop,
           (D N : ℝ) * ((∑' n : ℕ, (z n : ℝ))
              - ∑ n ∈ Finset.range N, (z n : ℝ)) < ε) :
    Irrational (∑' n : ℕ, (z n : ℝ)) := by
  sorry

/-! ## Peak-index (Borel) -/

@[blueprint "lem:borel-peak-set-infinite"
  (statement := /-- Let $\{\delta_n\}_{n=0}^\infty$ and $\{\mu_n\}_{n=0}^\infty$ be
    sequences of positive real numbers satisfying $\sum_{n=0}^\infty \delta_n < \infty$
    and $\limsup_{n \to \infty} \mu_n = \infty$ (expressed as: for every real $M$ there
    are infinitely many indices $n$ with $\mu_n > M$).  Then there are infinitely many
    indices $m \in \mathbb{N}$ such that
    \[ \mu_{m+1} > (1 + \delta_m)\, \mu_k \quad\text{for every } k \le m. \]
    Equivalently, the peak-index set
    $\mathcal{P} \coloneq \{m : \mu_{m+1} > (1+\delta_m) \max_{k \le m} \mu_k\}$
    is unbounded. -/)
  (proof := /-- Assume towards a contradiction that the set $\mathcal{P}$ is finite, and
    let $n_0$ be its largest element.  Then for every integer $n \ge n_0 + 1$, the
    definition of $\mathcal{P}$ fails at $m = n$, so
    $\mu_{n+1} \le (1 + \delta_n) \mu_k$ for some $k \le n$; by induction on $n$ along
    the telescoping product we obtain
    \[ \mu_{n+1} \le \mu_{n_0+1} \prod_{k = n_0 + 1}^{n} (1 + \delta_k)
       \le \mu_{n_0+1} \prod_{k=0}^{\infty} (1 + \delta_k). \]
    Because $\sum_{k=0}^\infty \delta_k < \infty$ and every $\delta_k > 0$, the infinite
    product is finite: $\prod_{k=0}^\infty (1 + \delta_k) \le \exp \sum_{k=0}^\infty \delta_k$.
    Hence $\{\mu_n\}_{n \in \mathbb{N}}$ is bounded, contradicting the hypothesis
    $\limsup_{n \to \infty} \mu_n = \infty$.  Therefore $\mathcal{P}$ is infinite, i.e.,
    meets every tail of $\mathbb{N}$. -/)
  (title := /-- Borel peak-index lemma -/)
  (latexEnv := "lemma")]
lemma borel_peak_set_infinite
    (δ : ℕ → ℝ) (hδ_pos : ∀ n, 0 < δ n)
    (hδ_sum : Summable δ)
    (μ : ℕ → ℝ) (hμ_pos : ∀ n, 0 < μ n)
    (hμ_limsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M < μ n) :
    ∃ᶠ m in Filter.atTop, ∀ k, k ≤ m → (1 + δ m) * μ k < μ (m + 1) := by
  sorry

/-! ## Dyadic block estimates -/

@[blueprint "lem:integral-weighted-pattern-poly"
  (statement := /-- Fix real numbers $\eta, \tau$ with $0 \le \eta < \tau$.  There exists a
    constant $C = C_{\eta, \tau} > 0$ such that for every monotone sequence
    $\{x_k\}_{k=0}^\infty$ of real numbers with $x_k \ge e$ for every $k$, every
    sequence $\{y_k\}_{k=0}^\infty$ of real numbers satisfying $y_k \ge 0$ for every
    $k$ and $y_k \le k^\eta$ for every $k \ge 1$, and every pair of integers
    $1 \le Q \le R$ with $x_k \ge k^{1+\tau}$ for all $k \in [Q, R]$, we have
    \[ \sum_{k=Q}^R \frac{y_k}{x_k} \le \frac{C}{x_Q^{(\tau - \eta)/(1 + \tau)}}. \]
    Here the implicit constant $C$ depends only on $\eta$ and $\tau$. -/)
  (proof := /-- Partition $\{k \in \mathbb{N} : Q \le k \le R\}$ into the dyadic blocks
    \[ I(j) \coloneq \{k \in [Q, R] : 2^j x_Q \le x_k < 2^{j+1} x_Q\}, \quad j = 0, 1, 2, \ldots, \]
    which cover $[Q, R]$ because $\{x_k\}$ is monotone and $x_k \ge x_Q$ on $[Q, R]$.
    Within $I(j)$ we have $x_k \ge 2^j x_Q$, so
    \[ \sum_{k=Q}^R \frac{y_k}{x_k} \le \sum_{j=0}^\infty \frac{\sum_{k \in I(j)} y_k}{2^j x_Q}. \]
    For $k \in I(j)$, the lower bound $x_k \ge k^{1+\tau}$ gives
    $k \le (2^{j+1} x_Q)^{1/(1+\tau)}$, whence $|I(j)| \le (2^{j+1} x_Q)^{1/(1+\tau)}$.
    Combined with $y_k \le k^\eta \le (2^{j+1} x_Q)^{\eta/(1+\tau)}$ on $I(j)$, this yields
    \[ \sum_{k \in I(j)} y_k \le (2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}. \]
    Substituting, and using the assumption $\tau > \eta$ to ensure convergence of the
    resulting geometric series, we obtain
    \[ \sum_{k=Q}^R \frac{y_k}{x_k}
         \le \frac{2^{(1+\eta)/(1+\tau)}}{x_Q^{(\tau - \eta)/(1+\tau)}}
           \sum_{j=0}^\infty 2^{-j(\tau-\eta)/(1+\tau)}
         \ll \frac{1}{x_Q^{(\tau-\eta)/(1+\tau)}}, \]
    with implicit constant depending only on $\eta$ and $\tau$. -/)
  (title := /-- Dyadic block estimate at polynomial growth -/)
  (latexEnv := "lemma")]
lemma integral_weighted_pattern_poly
    (η τ : ℝ) (hη : 0 ≤ η) (hτ : η < τ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℕ → ℝ) (Q R : ℕ),
        Monotone x → (∀ k, Real.exp 1 ≤ x k) →
        (∀ k, 0 ≤ y k) → (∀ k, 1 ≤ k → y k ≤ (k : ℝ) ^ η) →
        1 ≤ Q → Q ≤ R →
        (∀ k, Q ≤ k → k ≤ R → (k : ℝ) ^ (1 + τ) ≤ x k) →
        (∑ k ∈ Finset.Icc Q R, y k / x k) ≤ C / (x Q) ^ ((τ - η) / (1 + τ)) := by
  sorry

@[blueprint "lem:integral-weighted-pattern-exp"
  (statement := /-- Fix a real number $\eta \ge 0$.  There exists a constant
    $C = C_\eta > 0$ such that for every monotone sequence $\{x_k\}_{k=0}^\infty$ of
    real numbers with $x_k \ge e$ for every $k$, every sequence $\{y_k\}_{k=0}^\infty$
    with $y_k \ge 0$ for every $k$ and $y_k \le k^\eta$ for every $k \ge 1$, and every
    pair of integers $1 \le Q \le R$ with $x_k \ge e^k$ for all $k \in [Q, R]$,
    \[ \sum_{k=Q}^R \frac{y_k}{x_k} \le C\, \frac{(\log x_Q)^{1+\eta}}{x_Q}. \]
    The implicit constant depends only on $\eta$. -/)
  (proof := /-- Partition $\{k \in \mathbb{N} : Q \le k \le R\}$ into the dyadic blocks
    $I(j) \coloneq \{k \in [Q, R] : 2^j x_Q \le x_k < 2^{j+1} x_Q\}$ for $j = 0, 1, 2, \ldots$,
    which cover $[Q, R]$ because $\{x_k\}$ is monotone with $x_k \ge x_Q$.  Within $I(j)$ we
    have $x_k \ge 2^j x_Q$, so
    \[ \sum_{k=Q}^R \frac{y_k}{x_k} \le
       \sum_{j=0}^\infty \frac{\sum_{k \in I(j)} y_k}{2^j x_Q}. \]
    For $k \in I(j)$, the exponential lower bound $e^k \le x_k \le 2^{j+1} x_Q$ yields
    $k \le \log(2^{j+1} x_Q) \ll j + \log x_Q$, so $y_k \le k^\eta \ll (j + \log x_Q)^\eta$.
    Combining with the elementary bound $|I(j)| \le \max I(j) \ll j + \log x_Q$, we find
    $\sum_{k \in I(j)} y_k \ll (j + \log x_Q)^{1+\eta}$.  A routine comparison with the
    series $\sum_{j=0}^\infty (j + L)^{1+\eta} / 2^j \ll L^{1+\eta}$ (valid for $L \ge 1$)
    yields
    \[ \sum_{k=Q}^R \frac{y_k}{x_k} \ll \frac{(\log x_Q)^{1+\eta}}{x_Q}, \]
    with implicit constant depending only on $\eta$. -/)
  (title := /-- Dyadic block estimate at exponential growth -/)
  (latexEnv := "lemma")]
lemma integral_weighted_pattern_exp
    (η : ℝ) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℕ → ℝ) (Q R : ℕ),
        Monotone x → (∀ k, Real.exp 1 ≤ x k) →
        (∀ k, 0 ≤ y k) → (∀ k, 1 ≤ k → y k ≤ (k : ℝ) ^ η) →
        1 ≤ Q → Q ≤ R →
        (∀ k, Q ≤ k → k ≤ R → Real.exp (k : ℝ) ≤ x k) →
        (∑ k ∈ Finset.Icc Q R, y k / x k) ≤
          C * (Real.log (x Q)) ^ (1 + η) / (x Q) := by
  sorry

/-! ## Asymptotic reduction: liminf ⇒ lim for slower rate -/

@[blueprint "lem:liminf-root-implies-lim-smaller-root"
  (statement := /-- Let $a : \mathbb{N} \to \mathbb{N}$ be a sequence of positive integers,
    and let $\vartheta, \theta \in \mathbb{R}$ with $1 < \theta < \vartheta$.  Suppose
    that
    \[ \liminf_{n \to \infty} a_n^{1/\vartheta^n} > 1, \]
    meaning: there exists $c > 1$ such that $c < a_n^{1/\vartheta^n}$ eventually in $n$.
    Then
    \[ \lim_{n \to \infty} a_n^{1/\theta^n} = \infty, \]
    i.e., $a_n^{1/\theta^n} \to \infty$ as $n \to \infty$ along the filter
    $\mathrm{atTop}$. -/)
  (proof := /-- By hypothesis, pick $c > 1$ such that $\log c < \log a_n / \vartheta^n$
    for all sufficiently large $n$.  Then
    \[ \frac{\log a_n}{\theta^n} = \frac{\log a_n}{\vartheta^n} \cdot
       \Bigl(\frac{\vartheta}{\theta}\Bigr)^n \ge (\log c) \cdot
       \Bigl(\frac{\vartheta}{\theta}\Bigr)^n. \]
    Since $\vartheta / \theta > 1$ and $\log c > 0$, the right-hand side tends to
    $+\infty$ as $n \to \infty$.  Exponentiating gives
    $a_n^{1/\theta^n} = \exp(\log a_n / \theta^n) \to \infty$. -/)
  (title := /-- Growth upgrade: liminf at fast rate $\vartheta$ yields limit $\infty$ at slower rate $\theta$ -/)
  (latexEnv := "lemma")]
lemma liminf_root_implies_lim_smaller_root
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n)
    (ϑ θ : ℝ) (hθ : 1 < θ) (hϑθ : θ < ϑ)
    (h_liminf : ∃ c : ℝ, 1 < c ∧
      ∀ᶠ n in Filter.atTop, c < (a n : ℝ) ^ ((1 : ℝ) / ϑ ^ n)) :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / θ ^ n))
      Filter.atTop Filter.atTop := by
  sorry

/-! ## The local peak ratio bound (Lemma 3.5) -/

@[blueprint "lem:local-peak-bound"
  (statement := /-- Fix a positive integer $d \ge 1$, weights $w : \mathbb{N} \to \mathbb{N}$
    with $w_{d-1} \ge 1$, and a real number $c > 1$ satisfying
    $P_{\mathbf{w}}(c) = 0$ (\cref{def:char-polynomial}).  Set
    $W \coloneq \max_{0 \le j < d} w_j$.  Let $a : \mathbb{N} \to \mathbb{N}$ be a
    sequence of positive integers, write $\mu_n \coloneq \log a_n / c^n$, and take
    indices $P, Q \in \mathbb{N}$ with $Q \ge 1$, $P \le Q$, and $P + d \le Q + 2$
    (equivalently $Q \ge P + d - 2$).  If the local-peak condition
    \[ \Bigl(1 + \frac{1}{Q^2}\Bigr) \mu_k < \mu_{Q+1} \quad \text{for every } k
       \in [P, Q] \]
    holds, then
    \[ \frac{\prod_{k = P}^{Q} a_k^{W}}{\mathrm{wp}_{d, \mathbf{w}}(a, Q+2-d)}
         \le a_{Q+1}^{-1/(Q^2 + 1)}, \]
    where $\mathrm{wp}_{d,\mathbf{w}}$ is the weighted product of
    \cref{def:weighted-prod-real}. -/)
  (proof := /-- Let $Q_0 \coloneq Q + 2 - d$, so that $Q_0 \ge P$ (equivalent to
    $P + d \le Q + 2$).  The identity $P_{\mathbf{w}}(c) = 0$ rearranges to
    $W c^{d-1} = (c - 1) \sum_{j=0}^{d-1} w_j c^j$, from which the geometric-series
    inequality
    \[ W \sum_{k=P}^Q c^k \le W \sum_{k=1}^Q c^k \le \frac{W c^{Q+1}}{c - 1}
         = c^{Q_0} \frac{W c^{d-1}}{c - 1} = c^{Q_0} \sum_{j=0}^{d-1} w_j c^j \]
    follows.  Using $\mu_n = \log a_n / c^n$ and
    $\mathrm{wp}_{d,\mathbf{w}}(a, Q_0) = \exp(\sum_{j=0}^{d-1} w_j c^{Q_0 + j} \mu_{Q_0+j})$,
    we compute
    \[ \log \frac{\prod_{k=P}^{Q} a_k^W}{\mathrm{wp}_{d,\mathbf{w}}(a, Q_0)}
         = W \sum_{k=P}^Q c^k \mu_k - \sum_{k=Q_0}^{Q+1} w_{k-Q_0}\, c^k\, \mu_k. \]
    Split the first sum at $Q_0$: the terms with $P \le k \le Q_0 - 1$ contribute
    $W c^k \mu_k$ each; the terms with $Q_0 \le k \le Q$ combine with the second sum to
    give $(W - w_{k-Q_0}) c^k \mu_k \ge 0$ plus the isolated term
    $-w_{d-1} c^{Q+1} \mu_{Q+1}$.  Applying the local-peak hypothesis $\mu_k
    \le \mu_{Q+1} / (1 + 1/Q^2)$ on $[P, Q]$ and the geometric-series bound above,
    we get
    \[ \log \frac{\prod_{k=P}^{Q} a_k^W}{\mathrm{wp}_{d,\mathbf{w}}(a, Q_0)}
         \le \frac{\mu_{Q+1}}{1 + 1/Q^2} \Bigl( W \sum_{k=P}^Q c^k
              - c^{Q_0} \sum_{j=0}^{d-2} w_j c^j \Bigr) - w_{d-1} c^{Q+1} \mu_{Q+1}. \]
    The bracketed quantity is at most $w_{d-1} c^{Q+1}$ by the geometric bound, and
    $w_{d-1} \ge 1$; collecting terms,
    \[ \log \frac{\prod_{k=P}^Q a_k^W}{\mathrm{wp}_{d,\mathbf{w}}(a, Q_0)}
         \le - \frac{(1/Q^2)}{1 + 1/Q^2}\, c^{Q+1} \mu_{Q+1}\, w_{d-1}
         \le -\frac{c^{Q+1} \mu_{Q+1}}{Q^2 + 1}
         = -\frac{\log a_{Q+1}}{Q^2 + 1}. \]
    Exponentiating yields the asserted bound
    $\prod_{k=P}^Q a_k^W / \mathrm{wp}_{d,\mathbf{w}}(a, Q_0) \le a_{Q+1}^{-1/(Q^2+1)}$. -/)
  (title := /-- Local peak ratio bound -/)
  (latexEnv := "lemma")]
lemma local_peak_bound
    (d : ℕ) (hd : 1 ≤ d)
    (w : ℕ → ℕ) (hw_last : 1 ≤ w (d - 1))
    (c : ℝ) (hc_gt : 1 < c) (hc_root : char_polynomial d w c = 0)
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n)
    (P Q : ℕ) (hQ_pos : 1 ≤ Q) (hPQ_le : P ≤ Q) (hPQ_range : P + d ≤ Q + 2)
    (hmu_peak : ∀ k, P ≤ k → k ≤ Q →
      (1 + (1 : ℝ) / (Q : ℝ) ^ 2) * (Real.log (a k : ℝ) / c ^ k)
        < Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) :
    (∏ k ∈ Finset.Icc P Q, (a k : ℝ) ^ ((Finset.range d).sup w))
        / weighted_prod_real d w a (Q + 2 - d)
      ≤ (a (Q + 1) : ℝ) ^ (- (1 : ℝ) / ((Q : ℝ) ^ 2 + 1)) := by
  sorry

/-! ## Main proposition: tail estimate for the Erdős–Graham series -/

@[blueprint "lem:erdos1051-tail-liminf-zero"
  (statement := /-- Assume the hypotheses of \cref{thm:erdos1051-gen}: fix $d \ge 1$,
    weights $w : \mathbb{N} \to \mathbb{N}$ with $w_{d-1} \ge 1$, positive integer
    sequences $a, b$ with $a$ monotone, real exponents $0 < \eta < \tau$ with
    $b_n \le (n+1)^\eta$ and $\mathrm{wp}_{d,\mathbf{w}}(a, n) \ge (n+1)^{1+\tau}$ for
    every $n \in \mathbb{N}$, a characteristic root $c > 1$ with
    $P_{\mathbf{w}}(c) = 0$, and the limsup hypothesis
    \[ \limsup_{n \to \infty} a_n^{1/c^n} = \infty. \]
    Set $D_N \coloneq \prod_{k=0}^{N-1} a_k^{W}$, where $W = \max_{0 \le j < d} w_j$,
    and let $S \coloneq S_{\mathbf{w}}(a, b)$ be the weighted series
    (\cref{def:weighted-series}).  Then for every $\varepsilon > 0$, the inequality
    \[ D_N \Bigl( S - \sum_{m = 0}^{N - d}
         \frac{b_m}{\mathrm{wp}_{d,\mathbf{w}}(a, m)} \Bigr) < \varepsilon \]
    holds for infinitely many $N \in \mathbb{N}$.  Equivalently,
    $\liminf_{N \to \infty} D_N r_N = 0$, where $r_N$ is the tail
    $S - \sum_{m=0}^{N-d} b_m / \mathrm{wp}_{d,\mathbf{w}}(a, m)$. -/)
  (proof := /-- Write $\mu_n \coloneq \log a_n / c^n$ and $\delta_n \coloneq 1/(n+1)^2$;
    then the limsup hypothesis reads $\limsup_n \mu_n = \infty$, and
    $\sum_{n=0}^\infty \delta_n < \infty$.  By \cref{lem:borel-peak-set-infinite},
    the set
    $\mathcal{P} \coloneq \{m : \mu_{m+1} > (1+\delta_m) \max_{k \le m} \mu_k\}$
    is infinite, and $\mu_{n+1} \to \infty$ along $\mathcal{P}$.

    Set $\alpha \coloneq (\tau - \eta)/(1 + \tau) > 0$, $M \coloneq \lceil 2/\alpha \rceil$,
    and choose
    $A \coloneq \max\{ M W + 1, \prod_{n=0}^\infty (1+\delta_n), W \sup_{x \ge 1} x^2 / c^x\}$,
    which is finite.  Split the proof into three cases according to the growth behavior of
    $x_{N+1} \coloneq \mathrm{wp}_{d, \mathbf{w}}(a, N+1)$.

    \medskip \noindent\emph{Case (A).}  There are infinitely many $N$ with $x_{N+1}
    \ge D_N^M$.  By \cref{lem:integral-weighted-pattern-poly} with growth exponent
    $1 + \tau$, the tail satisfies $r_N \ll x_{N+1}^{-\alpha}$, so
    $D_N r_N \ll D_N / x_{N+1}^\alpha \le x_{N+1}^{1/M - \alpha} \to 0$
    because $1/M \le \alpha / 2$ and $x_{N+1} \to \infty$.

    \medskip \noindent\emph{Case (B).}  $a_n \ge e^n$ for every $n$.  For $N \in
    \mathcal{P}$ large, $x_n \ge a_n \ge e^n$, so
    \cref{lem:integral-weighted-pattern-exp} gives
    $r_N \ll (\log x_{N+1})^{1+\eta} / x_{N+1}$.  Applying
    \cref{lem:local-peak-bound} with $P = 1, Q = N$ yields
    $D_N / x_{N+1} \le a_{N+1}^{-1/(N^2+1)}$.  Combining,
    $\log(D_N r_N) \le -\log a_{N+1} / (N^2 + 1) + (1 + \eta) \log \log x_{N+1} + O(1)
    \ll -c^{N+1} \mu_{N+1} / (N^2 + 1) + O(N) + O(\log \mu_{N+1})$,
    which tends to $-\infty$ along $\mathcal{P}$ since $c > 1$ and $\mu_{N+1} \to \infty$.

    \medskip \noindent\emph{Case (C).}  Neither (A) nor (B) holds: $x_{n+1} < D_n^M$
    eventually, and $a_n < e^n$ for infinitely many $n$.  Taking $R \in \mathcal{P}$
    large and letting $P = P(R)$ be the largest index below $R$ with $a_P < e^P$, and
    $Q = Q(R)$ be the smallest element of a secondary peak-index set
    $\mathcal{P}^* \coloneq \{m \in [P+d, R] : \mu_{m+1} > 1 \text{ and }
    \mu_{m+1} > (1+\delta_m) \max_{P \le k \le m} \mu_k\}$, one shows successively
    \begin{itemize}
    \item $D_{P+k} \le D_P^{A^k}$ for $k \ge 0$ (iterated from $D_{n+1} \le D_n^{MW+1}$),
    \item $D_P \le a_P^{PW} \le e^{P^2 W}$,
    \item $\mu_{P+k} \le A^{k+1}$ for $k \ge 1$ (from the second point and the choice of $A$),
    \item $\max_{P \le k \le Q} \mu_k \le A^{d+2}$, $\mu_{Q+1} > (1+\delta_Q) \max_{P \le k \le Q} \mu_k$,
          and $\mu_{Q+1} > 1$.
    \end{itemize}
    Splitting $D_Q r_Q = \Sigma_1 + \Sigma_2$ with $\Sigma_1 = D_Q \sum_{k = Q+1}^R
    y_k / x_k$ and $\Sigma_2 = D_Q \sum_{k = R+1}^\infty y_k / x_k$, we estimate
    $\Sigma_1$ using \cref{lem:integral-weighted-pattern-exp} (valid because
    $a_n \ge e^n$ on $[P+1, R+1]$), \cref{lem:local-peak-bound} (with our $P, Q$), and
    the bound on $D_P$ to conclude
    $\log \Sigma_1(R) \le -c^{Q+1} / (Q^2 + 1) + O(Q^2) \to -\infty$.  For $\Sigma_2$
    we use \cref{lem:integral-weighted-pattern-poly},
    $\log D_Q \ll c^R$, and the bound
    $\log x_{R+1} \ge c^{R+1} \mu_{R+1}$ to obtain
    $\log \Sigma_2(R) \le c^{R+1} (-\alpha \mu_{R+1} + O(1)) \to -\infty$.
    Hence $D_Q r_Q \to 0$ along $\mathcal{P}$, completing Case (C).

    In all three cases $D_N r_N$ admits a subsequence tending to $0$, so
    $\liminf_{N \to \infty} D_N r_N = 0$, as claimed. -/)
  (title := /-- Vanishing tail liminf for the weighted Erd\H{o}s--Graham series -/)
  (latexEnv := "lemma")]
lemma erdos1051_tail_liminf_zero
    (d : ℕ) (hd : 1 ≤ d)
    (w : ℕ → ℕ) (hw_last : 1 ≤ w (d - 1))
    (a b : ℕ → ℕ)
    (ha_mono : Monotone a) (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (hb_bound : ∀ n, (b n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ η)
    (ha_growth : ∀ n, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ weighted_prod_real d w a n)
    (c : ℝ) (hc_gt : 1 < c) (hc_root : char_polynomial d w c = 0)
    (ha_limsup : ∀ M : ℝ,
      ∃ᶠ n in Filter.atTop, M < (a n : ℝ) ^ ((1 : ℝ) / c ^ n)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ᶠ N in Filter.atTop,
        (∏ k ∈ Finset.range N, (a k : ℝ) ^ ((Finset.range d).sup w))
          * ((∑' n : ℕ, (b n : ℝ) / weighted_prod_real d w a n)
              - (∑ m ∈ Finset.range (N + 1 - d),
                  (b m : ℝ) / weighted_prod_real d w a m))
        < ε := by
  sorry_using [borel_peak_set_infinite, integral_weighted_pattern_poly,
    integral_weighted_pattern_exp, local_peak_bound]

/-! ## Target theorems -/

@[blueprint "thm:erdos1051-gen"
  (statement := /-- Fix a positive integer $d$ and a tuple of non-negative integers
    $\mathbf{w} = (w_0, w_1, \ldots, w_{d-1})$ with $w_{d-1} \ge 1$.  Set
    $W = \max\{w_0, \ldots, w_{d-1}\}$ and let $c_{\mathbf{w}} \in (1, \infty)$ be the
    unique positive root of the characteristic polynomial $P_{\mathbf{w}}$ defined in
    \cref{def:char-polynomial}.  Let $a, b : \mathbb{N} \to \mathbb{N}$ be sequences of
    positive integers, with $a$ monotonically increasing (i.e., non-decreasing).  Suppose
    there exist real numbers $0 < \eta < \tau$ such that, for every $n \in \mathbb{N}$,
    \[ b_n \le (n+1)^\eta \quad\text{and}\quad a_n^{w_0} a_{n+1}^{w_1} \cdots
       a_{n+d-1}^{w_{d-1}} \ge (n+1)^{1+\tau}, \]
    and further that
    \[ \limsup_{n \to \infty} a_n^{1/c_{\mathbf{w}}^n} = \infty. \]
    Then the sum
    $S_{\mathbf{w}}(a, b) = \sum_{n=0}^\infty b_n /
    (a_n^{w_0} a_{n+1}^{w_1} \cdots a_{n+d-1}^{w_{d-1}})$ (\cref{def:weighted-series}) is
    irrational. -/)
  (proof := /-- For each $N \in \mathbb{N}$, define
    $D_N \coloneq \prod_{k=0}^{N-1} a_k^W$, a positive integer.  Define the rational
    sequence $z : \mathbb{N} \to \mathbb{Q}$ by
    $z_n = b_n / \mathrm{wp}_{d,\mathbf{w}}(a, n)$ if $n + d - 1 \le N$ eventually
    (i.e., the terms compatible with a given $D_N$).  More precisely, applying
    $\mathrm{wp}_{d, \mathbf{w}}(a, m) \mid D_N$ for every $m \le N - d$ (because
    $w_j \le W$ and each $a_{m+j}^{w_j}$ divides $a_{m+j}^W$, in turn a factor of
    $D_N$), we find that $D_N \cdot \sum_{m=0}^{N-d} b_m / \mathrm{wp}_{d,\mathbf{w}}(a, m)$
    is an integer for every $N \ge d$.

    By \cref{lem:erdos1051-tail-liminf-zero}, for every $\varepsilon > 0$ there are
    infinitely many $N$ with
    $D_N \bigl( S_{\mathbf{w}}(a, b) - \sum_{m=0}^{N - d}
       b_m / \mathrm{wp}_{d, \mathbf{w}}(a, m) \bigr) < \varepsilon$.  Summability of
    the series $\{(b_n : \mathbb{R}) / \mathrm{wp}_{d,\mathbf{w}}(a, n)\}$ follows from
    the growth hypothesis $\mathrm{wp}_{d,\mathbf{w}}(a, n) \ge (n+1)^{1+\tau}$ with
    $\tau > \eta \ge 0$ and $b_n \le (n+1)^\eta$ via
    $\sum_n (n+1)^{\eta - (1 + \tau)} < \infty$.  Also $b_n \ge 1$ infinitely often
    (since $b_n > 0$), so $z_n > 0$ infinitely often.

    Invoking \cref{lem:mahler-irrationality-criterion} with this $z$ and $D$, we conclude
    that $\sum_{n=0}^\infty (b_n : \mathbb{R}) / \mathrm{wp}_{d, \mathbf{w}}(a, n) =
    S_{\mathbf{w}}(a, b)$ is irrational. -/)
  (title := /-- Irrationality of the general weighted Erd\H{o}s--Graham series (Theorem 2) -/)
  (latexEnv := "theorem")]
theorem erdos1051_gen
    (d : ℕ) (hd : 1 ≤ d)
    (w : ℕ → ℕ) (hw_last : 1 ≤ w (d - 1))
    (a b : ℕ → ℕ)
    (ha_mono : Monotone a) (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (hb_bound : ∀ n, (b n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ η)
    (ha_growth : ∀ n, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ weighted_prod_real d w a n)
    (c : ℝ) (hc_gt : 1 < c) (hc_root : char_polynomial d w c = 0)
    (ha_limsup : ∀ M : ℝ,
      ∃ᶠ n in Filter.atTop, M < (a n : ℝ) ^ ((1 : ℝ) / c ^ n)) :
    Irrational (weighted_series d w a b) := by
  sorry_using [mahler_irrationality_criterion, erdos1051_tail_liminf_zero]

@[blueprint "thm:erdos1051-sharp-T1"
  (statement := /-- Fix a positive integer $d$, and let $\psi > 1$ be the unique positive
    solution of the equation $\psi^d = \psi^{d-1} + 1$.  Let $\{a_n\}_{n=0}^\infty$ be a
    monotonically increasing (i.e., non-decreasing) sequence of positive integers such
    that
    \[ \lim_{n \to \infty} a_n^{1/\psi^n} = \infty. \]
    Then the infinite sum
    \[ \sum_{n=0}^\infty \frac{1}{a_n a_{n+1} \cdots a_{n+d-1}} \]
    is irrational. -/)
  (proof := /-- We apply \cref{thm:erdos1051-gen} with weights $w_j = 1$ for $0 \le j < d$
    (so that $W = \max_j w_j = 1$), with $b_n = 1$, and with $c = \psi$.

    The identity $\psi^d = \psi^{d-1} + 1$ rewrites as $\psi^d - \psi^{d-1} - 1 = 0$.
    Since $\sum_{j=0}^{d-1} \psi^j = (\psi^d - 1)/(\psi - 1)$, we obtain
    \[ P_{(1, \ldots, 1)}(\psi) = (\psi - 1) \sum_{j=0}^{d-1} \psi^j - 1 \cdot \psi^{d-1}
         = (\psi^d - 1) - \psi^{d-1} = 0, \]
    so the characteristic-polynomial hypothesis of \cref{thm:erdos1051-gen} is verified.

    We next verify the growth hypotheses.  Since $\psi > 1$ and $b_n = 1$, the numerator
    bound $b_n \le (n+1)^\eta$ holds for any $\eta > 0$.  For the denominator bound, the
    hypothesis $\lim a_n^{1/\psi^n} = \infty$ gives $\log a_n \ge \psi^n$ eventually,
    hence $a_n \ge e^{\psi^n}$ eventually, which dominates every polynomial
    $(n+1)^{1+\tau}$ for $\tau > 0$.  Monotonicity of $a$ then yields
    $a_n a_{n+1} \cdots a_{n+d-1} \ge a_n^d$, which is at least $(n+1)^{1+\tau}$
    eventually.  For the finitely many remaining indices, modifying finitely many terms
    of $\{a_n\}$ can adjust $S_{(1,\ldots,1)}(a, 1)$ only by a rational number, leaving
    irrationality invariant.

    The limsup hypothesis $\limsup a_n^{1/\psi^n} = \infty$ follows from the stronger
    $\lim a_n^{1/\psi^n} = \infty$.  Invoking \cref{thm:erdos1051-gen} yields
    irrationality of $\sum_{n=0}^\infty 1 / (a_n a_{n+1} \cdots a_{n+d-1})$. -/)
  (title := /-- Sharp irrationality: Theorem 1 Part 1 -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_T1
    (d : ℕ) (hd : 1 ≤ d)
    (ψ : ℝ) (hψ_gt : 1 < ψ) (hψ_eq : ψ ^ d = ψ ^ (d - 1) + 1)
    (a : ℕ → ℕ) (ha_mono : Monotone a) (ha_pos : ∀ n, 0 < a n)
    (ha_grow : Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / ψ ^ n))
                 Filter.atTop Filter.atTop) :
    Irrational (∑' n : ℕ, 1 / (∏ j ∈ Finset.range d, (a (n + j) : ℝ))) := by
  sorry_using [erdos1051_gen]

@[blueprint "thm:erdos1051-question"
  (statement := /-- Let $\{a_n\}_{n=0}^\infty$ be a strictly increasing sequence of
    positive integers satisfying
    \[ \liminf_{n \to \infty} a_n^{1/2^n} > 1. \]
    Then the infinite sum
    \[ \sum_{n=0}^\infty \frac{1}{a_n a_{n+1}} \]
    is irrational.  This answers affirmatively the original Question 1051 of
    Erd\H{o}s and Graham. -/)
  (proof := /-- Let $\varphi = (1 + \sqrt 5)/2$ be the golden ratio, which is the unique
    positive root of $x^2 = x + 1$; in particular $\varphi < 2$.  From the hypothesis
    $\liminf_{n \to \infty} a_n^{1/2^n} > 1$ and
    \cref{lem:liminf-root-implies-lim-smaller-root} applied with $\vartheta = 2$ and
    $\theta = \varphi$ (using $1 < \varphi < 2 = \vartheta$), we conclude
    \[ \lim_{n \to \infty} a_n^{1/\varphi^n} = \infty. \]

    We now apply \cref{thm:erdos1051-sharp-T1} with $d = 2$ and $\psi = \varphi$.  The
    equation $\psi^d = \psi^{d-1} + 1$ specializes to $\varphi^2 = \varphi + 1$, which
    holds by definition of the golden ratio, so the characteristic-polynomial hypothesis
    is satisfied.  Strict monotonicity implies monotonicity.  Thus
    \cref{thm:erdos1051-sharp-T1} yields that the sum
    $\sum_{n=0}^\infty 1 / (a_n a_{n+1})$ is irrational. -/)
  (title := /-- Erd\H{o}s--Graham Question 1051 (affirmative answer) -/)
  (latexEnv := "theorem")]
theorem erdos1051_question
    (a : ℕ → ℕ) (ha_mono : StrictMono a) (ha_pos : ∀ n, 0 < a n)
    (ha_liminf : ∃ c : ℝ, 1 < c ∧
      ∀ᶠ n in Filter.atTop, c < (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) :
    Irrational (∑' n : ℕ, 1 / ((a n : ℝ) * (a (n + 1) : ℝ))) := by
  sorry_using [erdos1051_sharp_T1, liminf_root_implies_lim_smaller_root]

/-! ## Negative part: construction of rational examples -/

@[blueprint "lem:negative-interval-cover"
  (statement := /-- Fix a positive integer $d \ge 1$ and weights
    $w : \mathbb{N} \to \mathbb{N}$ with $w_{d-1} \ge 1$.  Let
    $\{\beta_n\}_{n=0}^\infty$ and $\{\gamma_n\}_{n=0}^\infty$ be monotonically increasing
    sequences of positive integers with $\beta_n \le \gamma_n$ for every $n$, satisfying:
    \begin{enumerate}
    \item $\sum_{n=0}^\infty 1 / \mathrm{wp}_{d, \mathbf{w}}(\beta, n) < \infty$
          (\cref{def:weighted-prod-real});
    \item $\lim_{n \to \infty} \beta_n / \gamma_n = 0$;
    \item $\lim_{n \to \infty} \bigl(\prod_{j=0}^{d-2} (\beta_{n+j}/\gamma_{n+j+1})^{w_j}\bigr)
            (\beta_{n+d-1}/\beta_{n+d})^{w_{d-1}} \cdot \beta_{n+d-1} = \infty$.
    \end{enumerate}
    Then there exists an integer sequence $\{a_n\}_{n=0}^\infty$ with
    $\beta_n \le a_n \le \gamma_n$ for every $n$ and $S_{\mathbf{w}}(a, 1) \in \mathbb{Q}$. -/)
  (proof := /-- Let $J_n \coloneq [\beta_n, \gamma_n] \cap \mathbb{N}$ for every $n$; this
    is a non-empty finite interval by $\beta_n \le \gamma_n$.  We show that there exists
    an integer $M \in \mathbb{N}$ such that for every $N \ge M$ and every choice of
    $a_n \in J_n$, $1 \le n \le N$, the closed interval
    \[ I_N(a_1, \ldots, a_N) \coloneq
         [\,S(a_1, \ldots, a_N, \gamma_{N+1}, \gamma_{N+2}, \ldots),\;
             S(a_1, \ldots, a_N, \beta_{N+1}, \beta_{N+2}, \ldots)\,] \]
    equals the union over $a_{N+1} \in J_{N+1}$ of the intervals
    $I_{N+1}(a_1, \ldots, a_{N+1})$ (where $S$ denotes the weighted series
    $S_{\mathbf{w}}$).  Granted this, the set
    $\{S_{\mathbf{w}}(a, 1) : a_n \in J_n \text{ for every } n\}$ is a finite union of
    non-degenerate closed bounded intervals, and so contains a rational number.

    To exhibit $M$, we need only check that for all sufficiently large $N$ and all
    admissible choices, the left endpoint of $I_{N+1}(a_1, \ldots, a_N, a_{N+1})$
    (for some $a_{N+1} \in J_{N+1}$, $a_{N+1} \ne \gamma_{N+1}$) does not exceed the
    right endpoint of $I_{N+1}(a_1, \ldots, a_N, a_{N+1} + 1)$:
    \[ S(a_1, \ldots, a_N, a_{N+1}, \gamma_{N+2}, \ldots)
         \le S(a_1, \ldots, a_N, a_{N+1} + 1, \beta_{N+2}, \ldots). \]
    Dropping the terms of the series with $n \ge N + 2$ (where this inequality is
    straightforward from $\beta_n \le \gamma_n$) and the terms $n \le N - d + 1$
    (cancelling on both sides), the inequality reduces to comparing the two terms
    $n = N - d + 2$ and $n = N - d + 3$:
    \begin{align*}
    &\frac{1}{a_{N-d+2}^{w_0} \cdots a_N^{w_{d-2}} a_{N+1}^{w_{d-1}}}
    + \frac{1}{a_{N-d+3}^{w_0} \cdots a_N^{w_{d-3}} a_{N+1}^{w_{d-2}} \gamma_{N+2}^{w_{d-1}}} \\
    &\le \frac{1}{a_{N-d+2}^{w_0} \cdots a_N^{w_{d-2}} (a_{N+1}+1)^{w_{d-1}}}
    + \frac{1}{a_{N-d+3}^{w_0} \cdots a_N^{w_{d-3}} (a_{N+1}+1)^{w_{d-2}} \beta_{N+2}^{w_{d-1}}}.
    \end{align*}
    Rearranging and using $\lim_{x \to \infty} x(1 - (x/(x+1))^{w_{d-1}}) = w_{d-1}$, the
    right side is uniformly bounded above by a constant depending only on $\mathbf{w}$,
    while the left side is at least
    $(\beta_{N-d+2}/\gamma_{N-d+3})^{w_0} \cdots (\beta_N/\gamma_{N+1})^{w_{d-2}}
    (\beta_{N+1}/\beta_{N+2})^{w_{d-1}} \beta_{N+1}$, which tends to $\infty$ by
    hypothesis (iii).  Therefore the inequality holds for all sufficiently large $N$
    and all allowed $a_n$, proving the covering claim. -/)
  (title := /-- Covering by admissible intervals (Lemma 4.1) -/)
  (latexEnv := "lemma")]
lemma negative_interval_cover
    (d : ℕ) (hd : 1 ≤ d)
    (w : ℕ → ℕ) (hw_last : 1 ≤ w (d - 1))
    (β γ : ℕ → ℕ)
    (hβ_mono : Monotone β) (hγ_mono : Monotone γ)
    (hβ_pos : ∀ n, 0 < β n) (hγ_pos : ∀ n, 0 < γ n)
    (hβγ : ∀ n, β n ≤ γ n)
    (h_sum : Summable (fun n : ℕ => 1 / weighted_prod_real d w β n))
    (h_ratio_lim :
      Filter.Tendsto (fun n : ℕ => (β n : ℝ) / γ n) Filter.atTop (nhds 0))
    (h_product_lim :
      Filter.Tendsto
        (fun n : ℕ =>
          (∏ j ∈ Finset.range (d - 1),
              ((β (n + j) : ℝ) / γ (n + j + 1)) ^ (w j))
            * ((β (n + d - 1) : ℝ) / β (n + d)) ^ (w (d - 1))
            * (β (n + d - 1) : ℝ))
        Filter.atTop Filter.atTop) :
    ∃ a : ℕ → ℕ,
      (∀ n, β n ≤ a n ∧ a n ≤ γ n) ∧
        ¬ Irrational (weighted_series d w a (fun _ => 1)) := by
  sorry

@[blueprint "thm:erdos1051-construction"
  (statement := /-- Fix a positive integer $d \ge 1$ and weights
    $w : \mathbb{N} \to \mathbb{N}$ with $w_{d-1} \ge 1$.  Let $c > 1$ satisfy the
    relation
    \[ (c - 1) \sum_{j=0}^{d-1} w_j\, c^j = c^{d-1}, \]
    i.e., $c$ is a positive root of the auxiliary polynomial
    $\widetilde{P}_{\mathbf{w}}(x) = (x-1) \sum_{j=0}^{d-1} w_j x^j - x^{d-1}$.
    Then for every real number $C > 1$ there exists a strictly increasing sequence
    $\{a_n\}_{n=0}^\infty$ of positive integers with
    \[ \lim_{n \to \infty} a_n^{1/c^n} = C \quad\text{and}\quad
       S_{\mathbf{w}}(a, 1) \in \mathbb{Q}, \]
    where $S_{\mathbf{w}}(a, 1)$ is the weighted series (\cref{def:weighted-series}) with
    numerator sequence identically equal to $1$. -/)
  (proof := /-- Set $\beta_n \coloneq \lfloor C^{c^n + n^2 + 1} \rfloor$ and
    $\gamma_n \coloneq \lfloor C^{c^n + n^2 + n} \rfloor$ for every $n \in \mathbb{N}$.
    Both are monotone increasing sequences of positive integers for $n \ge 1$, with
    $\beta_n \le \gamma_n$.  By inspection, $\beta_n / \gamma_n \le C^{-n + 1} \to 0$
    and $\sum_n 1 / \mathrm{wp}_{d, \mathbf{w}}(\beta, n) \le \sum_n C^{-(1+\tau) c^n}$
    converges for any $\tau > 0$.

    For the key product limit in \cref{lem:negative-interval-cover}, compute
    \begin{align*}
    &\Bigl(\prod_{j=0}^{d-2} (\beta_{n+j}/\gamma_{n+j+1})^{w_j}\Bigr)
    (\beta_{n+d-1}/\beta_{n+d})^{w_{d-1}} \beta_{n+d-1} \\
    &\hspace{2em} = C^{\sum_{j=0}^{d-1} w_j (c^{n+j} - c^{n+j+1}) + c^{n+d-1} + n^2 + O(n)}
       = C^{-(c-1) c^n \sum_{j=0}^{d-1} w_j c^j + c^{n+d-1} + n^2 + O(n)}.
    \end{align*}
    Using the identity $(c - 1) \sum_{j=0}^{d-1} w_j c^j = c^{d-1}$, the exponents of
    $c^n$ cancel, leaving $n^2 + O(n)$; since $C > 1$, this quantity tends to $+\infty$.

    By \cref{lem:negative-interval-cover}, there exists an integer sequence $\{a_n\}$
    with $\beta_n \le a_n \le \gamma_n$ for every $n$ and $S_{\mathbf{w}}(a, 1) \in
    \mathbb{Q}$.  The growth bound $\beta_n \le a_n \le \gamma_n$ immediately yields
    $a_n^{1/c^n} \to C$.  To make $\{a_n\}$ strictly increasing we redefine the finite
    initial block $a_n \coloneq n + 1$ for those $n$ where the original sequence is not
    yet strictly increasing; since $\gamma_n \ll \beta_{n+1}$ for large $n$, the
    resulting sequence is eventually strictly increasing, and modifying a finite prefix
    leaves the sum rational and the limit $\lim a_n^{1/c^n} = C$ unchanged. -/)
  (title := /-- Construction of rational sums at prescribed growth $c$ -/)
  (latexEnv := "theorem")]
theorem erdos1051_construction
    (d : ℕ) (hd : 1 ≤ d)
    (w : ℕ → ℕ) (hw_last : 1 ≤ w (d - 1))
    (c : ℝ) (hc_gt : 1 < c)
    (hc_root : (c - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * c ^ j) = c ^ (d - 1))
    (C : ℝ) (hC : 1 < C) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / c ^ n))
        Filter.atTop (nhds C) ∧
      ¬ Irrational (weighted_series d w a (fun _ => 1)) := by
  sorry_using [negative_interval_cover]

@[blueprint "thm:erdos1051-sharp-T2"
  (statement := /-- Fix a positive integer $d$, and let $\psi > 1$ be the unique positive
    solution of $\psi^d = \psi^{d-1} + 1$.  For every real number $C > 1$, there exists
    a strictly increasing sequence $\{a_n\}_{n=0}^\infty$ of positive integers satisfying
    \[ \lim_{n \to \infty} a_n^{1/\psi^n} = C \quad\text{and}\quad
         \sum_{n=0}^\infty \frac{1}{a_n a_{n+1} \cdots a_{n+d-1}} \in \mathbb{Q}. \]
    This is Theorem 1 Part 2 of the paper. -/)
  (proof := /-- Apply \cref{thm:erdos1051-construction} with weights $w_j = 1$ for
    $0 \le j < d$ and with $c = \psi$.  We must verify that $\psi$ is a positive root
    of the auxiliary polynomial $\widetilde{P}_{(1,\ldots,1)}$, equivalently that
    $(\psi - 1) \sum_{j=0}^{d-1} \psi^j = \psi^{d-1}$.  Using
    $\sum_{j=0}^{d-1} \psi^j = (\psi^d - 1)/(\psi - 1)$, the left side simplifies to
    $\psi^d - 1$; the identity $\psi^d = \psi^{d-1} + 1$ is equivalent to
    $\psi^d - 1 = \psi^{d-1}$, exactly as required.

    \cref{thm:erdos1051-construction} provides a strictly increasing sequence $\{a_n\}$
    of positive integers with $a_n^{1/\psi^n} \to C$ and $S_{(1, \ldots, 1)}(a, 1) =
    \sum_{n=0}^\infty 1/(a_n a_{n+1} \cdots a_{n+d-1}) \in \mathbb{Q}$, as required. -/)
  (title := /-- Sharp rational construction: Theorem 1 Part 2 -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_T2
    (d : ℕ) (hd : 1 ≤ d)
    (ψ : ℝ) (hψ_gt : 1 < ψ) (hψ_eq : ψ ^ d = ψ ^ (d - 1) + 1)
    (C : ℝ) (hC : 1 < C) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / ψ ^ n))
        Filter.atTop (nhds C) ∧
      ¬ Irrational (∑' n : ℕ, 1 / (∏ j ∈ Finset.range d, (a (n + j) : ℝ))) := by
  sorry_using [erdos1051_construction]
