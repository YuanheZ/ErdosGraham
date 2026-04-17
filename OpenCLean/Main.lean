import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 0

/-! # Irrationality of rapidly converging series (Erdős–Graham problem 1051)

This blueprint formalises the irrationality results of Barreto–Kang–Kim–Kovač–Zhang
on Erdős and Graham's 1051st problem. The three target theorems are:

* `erdos1051_gen`           — the weighted generalisation (Theorem 1.2 of the paper);
* `erdos1051_sharp_T1`      — the sharp irrationality statement (Theorem 1.1(1));
* `erdos1051_sharp_T2`      — the sharp negative counterpart (Theorem 1.1(2));
* `erdos1051_question`      — the original Erdős–Graham question (1980).

All proofs are placeholders (`sorry` / `sorry_using`).
-/

--------------------------------------------------------------------------------
-- Layer 1: Core definitions (global context)
--------------------------------------------------------------------------------

@[blueprint "def:max-weight"
  (statement := /-- Fix a positive integer $d$ and a tuple of non-negative integers
    $\mathbf{w} = (w_0, w_1, \dots, w_{d-1})$ with $w_{d-1} \geq 1$.
    The \emph{maximal weight} is the integer
    \[ W \coloneq \max\{w_0, w_1, \dots, w_{d-1}\}. \] -/)
  (title := /-- Maximal Weight $W$ -/)
  (latexEnv := "definition")]
noncomputable def max_weight (d : ℕ) (w : ℕ → ℕ) : ℕ :=
  (Finset.range d).sup w

@[blueprint "def:P-w-polynomial"
  (statement := /-- Fix $d$, $\mathbf{w}$, and the maximal weight $W$ as in
    \cref{def:max-weight}. The \emph{characteristic polynomial} of the tuple
    $\mathbf{w}$ is the real-valued function $P_{\mathbf{w}} : \mathbb{R} \to \mathbb{R}$
    defined for $x \in \mathbb{R}$ by
    \[ P_{\mathbf{w}}(x) \coloneq (x - 1) \sum_{j=0}^{d-1} w_j\, x^{j} - W\, x^{d-1}. \] -/)
  (title := /-- The Polynomial $P_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def P_w_polynomial (d : ℕ) (w : ℕ → ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * x ^ j)
    - ((max_weight d w) : ℝ) * x ^ (d - 1)

@[blueprint "def:series-S-w"
  (statement := /-- Fix a positive integer $d$ and a tuple of non-negative integers
    $\mathbf{w} = (w_0, \dots, w_{d-1})$. For sequences of positive integers
    $\{a_n\}_{n=1}^\infty$ and $\{b_n\}_{n=1}^\infty$, the \emph{weighted series}
    is the real number
    \[ S_{\mathbf{w}}(\{a_n\}, \{b_n\}) \coloneq
      \sum_{n=1}^{\infty} \frac{b_n}{a_n^{w_0}\, a_{n+1}^{w_1}\, \cdots\, a_{n+d-1}^{w_{d-1}}}, \]
    with the convention that the value is $0$ whenever the underlying series fails
    to converge. -/)
  (title := /-- The Weighted Series $S_{\mathbf{w}}(\{a_n\}, \{b_n\})$ -/)
  (latexEnv := "definition")]
noncomputable def series_S_w (d : ℕ) (w : ℕ → ℕ) (a b : ℕ → ℕ) : ℝ :=
  ∑' k : ℕ, (b (k + 1) : ℝ) /
    (∏ j ∈ Finset.range d, ((a (k + 1 + j)) : ℝ) ^ (w j))

--------------------------------------------------------------------------------
-- Layer 2: Infrastructure
--------------------------------------------------------------------------------

@[blueprint "lem:P-w-unique-positive-root"
  (statement := /-- Fix a positive integer $d$ and a tuple of non-negative integers
    $\mathbf{w} = (w_0, \dots, w_{d-1})$ with $w_{d-1} \geq 1$. Then the polynomial
    $P_{\mathbf{w}}$ of \cref{def:P-w-polynomial} has exactly one root $c_{\mathbf{w}}$
    in the open interval $(1, \infty)$; moreover, $P_{\mathbf{w}}(x) < 0$ for all
    $x \in (0, 1]$. -/)
  (proof := /-- We first show $P_{\mathbf{w}}(x) < 0$ on $(0, 1]$.
    For $x \in (0, 1]$ we have $x - 1 \leq 0$ and
    $\sum_{j=0}^{d-1} w_j x^j \geq 0$, so the first summand is non-positive;
    the second summand $-Wx^{d-1}$ is strictly negative since $W \geq w_{d-1} \geq 1$.
    Hence $P_{\mathbf{w}}(x) < 0$.

    For $x \in (1, \infty)$, rewrite
    \[ P_{\mathbf{w}}(x) = (x - 1) Q(x) - W,
       \qquad Q(x) \coloneq w_{d-1}\, x^{d-1} - \sum_{j=0}^{d-2} (W - w_j)\, x^{j}. \]
    Because $w_{d-1} \geq 1$ and $W - w_j \geq 0$ for every $j$, the coefficient
    sequence of $Q$ has exactly one sign change; by Descartes' rule of signs,
    $Q$ has exactly one positive real root $x_0$ and $Q$ is strictly negative on
    $(0, x_0)$ and strictly positive on $(x_0, \infty)$. Consequently
    $(x-1)Q(x) - W$ is strictly increasing on $(x_0, \infty)$ and strictly
    decreasing on $(\max(1, x_0), x_0)$; combined with the boundary limits
    $\lim_{x \to \infty}((x-1)Q(x) - W) = \infty$ and
    $((x-1)Q(x) - W)\big|_{x=\max(1, x_0)} < 0$, the polynomial
    $P_{\mathbf{w}}$ acquires a unique zero in $(1, \infty)$. -/)
  (title := /-- Unique Positive Root of $P_{\mathbf{w}}$ -/)
  (latexEnv := "lemma")]
lemma P_w_unique_positive_root (d : ℕ) (hd : 0 < d)
    (w : ℕ → ℕ) (hW : 1 ≤ w (d - 1)) :
    ∃! c : ℝ, 1 < c ∧ P_w_polynomial d w c = 0 := by
  sorry

@[blueprint "lem:grow-rate-boost"
  (statement := /-- Let $\{a_n\}_{n=1}^{\infty}$ be a sequence of positive integers
    and let $\theta, \vartheta \in \mathbb{R}$ satisfy $1 < \theta < \vartheta$.
    If
    \[ \liminf_{n \to \infty} a_n^{1/\vartheta^{n}} > 1, \]
    then
    \[ \lim_{n \to \infty} a_n^{1/\theta^{n}} = \infty. \] -/)
  (proof := /-- By hypothesis there exist $\lambda > 1$ and $N_0 \in \mathbb{N}$
    with $a_n^{1/\vartheta^{n}} \geq \lambda$, equivalently
    $\log a_n \geq \vartheta^n\, \log \lambda$, for all $n \geq N_0$. Then for
    every such $n$,
    \[ a_n^{1/\theta^{n}}
        = \exp\!\Bigl(\frac{\log a_n}{\theta^{n}}\Bigr)
        \geq \exp\!\Bigl(\Bigl(\frac{\vartheta}{\theta}\Bigr)^{\!n}\, \log \lambda\Bigr). \]
    Since $\vartheta/\theta > 1$ and $\log \lambda > 0$, the exponent tends to
    $\infty$, hence $a_n^{1/\theta^{n}} \to \infty$. -/)
  (title := /-- Growth-Rate Boost for Rapidly Increasing Sequences -/)
  (latexEnv := "lemma")]
lemma grow_rate_boost (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a (n + 1))
    (θ ϑ : ℝ) (hθ : 1 < θ) (hθϑ : θ < ϑ)
    (hliminf : 1 < Filter.atTop.liminf
                  (fun n : ℕ => (a (n + 1) : ℝ) ^ ((ϑ ^ (n + 1))⁻¹))) :
    Filter.Tendsto
      (fun n : ℕ => (a (n + 1) : ℝ) ^ ((θ ^ (n + 1))⁻¹))
      Filter.atTop Filter.atTop := by
  sorry

@[blueprint "lem:mahler-criterion"
  (statement := /-- (Classical irrationality criterion, attributed to Mahler.)
    Let $\{z_n\}_{n=1}^{\infty}$ be non-negative rational numbers with
    $S \coloneq \sum_{n=1}^{\infty} z_n < \infty$ and $z_n > 0$ for infinitely
    many $n$. Let $\{D_N\}_{N=1}^{\infty}$ be positive integers such that
    $D_N \sum_{n=1}^{N} z_n \in \mathbb{Z}$ for every $N \in \mathbb{N}$.
    If for every $\varepsilon > 0$ there are infinitely many $N \in \mathbb{N}$
    satisfying
    \[ D_N\Bigl(S - \sum_{n=1}^{N} z_n\Bigr) < \varepsilon, \]
    then $S$ is irrational. -/)
  (proof := /-- Assume for contradiction that $S = p/q$ in lowest terms for some
    $p \in \mathbb{Z}$ and $q \in \mathbb{N}$. By the integrality hypothesis,
    $D_N \sum_{n=1}^{N} z_n$ is an integer, so
    $D_N\bigl(S - \sum_{n=1}^{N} z_n\bigr)$ is a rational number with denominator
    dividing $q$. Since $z_n > 0$ for infinitely many $n$, the tail
    $S - \sum_{n=1}^{N} z_n$ is strictly positive for every $N$; hence
    $D_N\bigl(S - \sum_{n=1}^{N} z_n\bigr)$ is a positive rational with denominator
    dividing $q$, and therefore at least $1/q$. This contradicts the hypothesis
    that this quantity is less than $\varepsilon \coloneq 1/(2q)$ for infinitely
    many $N$. -/)
  (title := /-- Mahler's Irrationality Criterion -/)
  (latexEnv := "lemma")]
lemma mahler_criterion
    (z : ℕ → ℚ) (hz_nonneg : ∀ n, 0 ≤ z (n + 1))
    (hz_summable : Summable (fun n : ℕ => ((z (n + 1)) : ℝ)))
    (hz_pos_inf : ∃ᶠ n in Filter.atTop, 0 < z (n + 1))
    (D : ℕ → ℕ) (hD_pos : ∀ N, 0 < D (N + 1))
    (hD_int : ∀ N, ∃ k : ℤ,
        ((D (N + 1)) : ℚ) * (∑ n ∈ Finset.range (N + 1), z (n + 1)) = k)
    (h_liminf_zero : ∀ ε : ℝ, 0 < ε →
        ∃ᶠ N in Filter.atTop,
          ((D (N + 1)) : ℝ) *
            ((∑' n : ℕ, ((z (n + 1)) : ℝ))
              - ∑ n ∈ Finset.range (N + 1), ((z (n + 1)) : ℝ)) < ε) :
    Irrational (∑' n : ℕ, ((z (n + 1)) : ℝ)) := by
  sorry

@[blueprint "lem:borel-peak-set"
  (statement := /-- (Peak-set lemma, after Borel.) Let $\{\delta_n\}_{n=1}^{\infty}$
    and $\{\mu_n\}_{n=1}^{\infty}$ be positive real sequences with
    $\sum_{n=1}^{\infty} \delta_n < \infty$ and
    $\limsup_{n \to \infty} \mu_n = \infty$. Then the set of ``peak indices''
    \[ \mathcal{P} \coloneq
      \Bigl\{ m \in \mathbb{N} \,:\,
         \mu_{m+1} > (1 + \delta_m)\, \max_{n \leq m} \mu_n \Bigr\} \]
    is infinite. -/)
  (proof := /-- Assume for contradiction that $\mathcal{P}$ is finite with
    largest element $n_0$. Then for every integer $n \geq n_0 + 1$ we have
    $\mu_{n+1} \leq (1 + \delta_n)\, \max_{k \leq n} \mu_k$. Iterating this bound,
    \[ \mu_{n+1}
        \leq \mu_{n_0+1} \prod_{k = n_0 + 1}^{n} (1 + \delta_k)
        \leq \mu_{n_0+1} \prod_{k=1}^{\infty} (1 + \delta_k). \]
    Since $\prod_{k=1}^{\infty}(1 + \delta_k) \leq
      \exp\!\bigl(\sum_{k=1}^{\infty} \delta_k\bigr) < \infty$, the sequence
    $\{\mu_n\}$ is uniformly bounded, contradicting
    $\limsup_{n \to \infty} \mu_n = \infty$. -/)
  (title := /-- Infinite Peak Set (Borel) -/)
  (latexEnv := "lemma")]
lemma borel_peak_set
    (δ μ : ℕ → ℝ) (hδ_pos : ∀ n, 0 < δ (n + 1)) (hμ_pos : ∀ n, 0 < μ (n + 1))
    (hδ_summable : Summable (fun n : ℕ => δ (n + 1)))
    (hμ_limsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M < μ (n + 1)) :
    { m : ℕ | μ (m + 2) > (1 + δ (m + 1)) *
              (Finset.range (m + 1)).sup' (Finset.nonempty_range_succ)
                 (fun k => μ (k + 1)) }.Infinite := by
  sorry

@[blueprint "lem:sum-yx-poly-bound"
  (statement := /-- (Dyadic polynomial bound.) Let $\eta, \tau \in \mathbb{R}$
    satisfy $0 \leq \eta < \tau$, and let $e \leq x_1 \leq x_2 \leq \cdots$ be a
    monotonically increasing sequence of real numbers. Assume that
    $0 \leq y_k \leq k^{\eta}$ for every $k \in \mathbb{N}$, and let
    $1 \leq Q \leq R$ be integers such that $x_k \geq k^{1+\tau}$ for every
    $k \in [Q, R] \cap \mathbb{Z}$. Then there exists a constant
    $C_{\eta, \tau} > 0$, depending only on $\eta$ and $\tau$, satisfying
    \[ \sum_{k=Q}^{R} \frac{y_k}{x_k}
        \leq \frac{C_{\eta, \tau}}{x_Q^{(\tau - \eta)/(1+\tau)}}. \] -/)
  (proof := /-- Partition $[Q, R] \cap \mathbb{Z}$ into the dyadic blocks
    $I(j) \coloneq \{k \in [Q, R] \cap \mathbb{Z}
      : 2^{j} x_Q \leq x_k \leq 2^{j+1} x_Q\}$ for $j \geq 0$. Then
    \[ \sum_{k=Q}^{R} \frac{y_k}{x_k}
        \leq \sum_{j \geq 0} \sum_{k \in I(j)} \frac{y_k}{x_k}
        \leq \sum_{j \geq 0} \frac{\sum_{k \in I(j)} y_k}{2^{j} x_Q}. \]
    For $k \in I(j)$ we have $y_k^{1+\tau} \leq k^{(1+\tau)\eta} \leq x_k^{\eta}
       \leq (2^{j+1} x_Q)^{\eta}$ and $k \leq (2^{j+1} x_Q)^{1/(1+\tau)}$, so
    $\#I(j) \leq (2^{j+1} x_Q)^{1/(1+\tau)}$ and
    $\sum_{k \in I(j)} y_k \leq (2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}$. Substituting
    gives
    \[ \sum_{k=Q}^{R} \frac{y_k}{x_k}
        \leq \sum_{j \geq 0} \frac{(2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}}{2^{j} x_Q}
        = \frac{C_{\eta, \tau}}{x_Q^{(\tau - \eta)/(1+\tau)}}, \]
    where $C_{\eta, \tau} \coloneq 2^{(1+\eta)/(1+\tau)} \sum_{j \geq 0}
    2^{-j(\tau - \eta)/(1+\tau)}$ is finite because $\tau > \eta$. -/)
  (title := /-- Dyadic Polynomial Bound -/)
  (latexEnv := "lemma")]
lemma sum_yx_poly_bound
    (η τ : ℝ) (hη : 0 ≤ η) (hητ : η < τ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℕ → ℝ) (Q R : ℕ),
        Real.exp 1 ≤ x 1 →
        Monotone x →
        (∀ k, 0 ≤ y k) →
        (∀ k, y k ≤ (k : ℝ) ^ η) →
        1 ≤ Q → Q ≤ R →
        (∀ k, Q ≤ k → k ≤ R → (k : ℝ) ^ (1 + τ) ≤ x k) →
        (∑ k ∈ Finset.Icc Q R, y k / x k)
          ≤ C / (x Q) ^ ((τ - η) / (1 + τ)) := by
  sorry

@[blueprint "lem:sum-yx-exp-bound"
  (statement := /-- (Dyadic exponential bound.) Let $\eta \geq 0$ be a real
    number, and let $e \leq x_1 \leq x_2 \leq \cdots$ be a monotonically
    increasing sequence of real numbers. Assume $0 \leq y_k \leq k^{\eta}$ for
    every $k \in \mathbb{N}$, and let $1 \leq Q \leq R$ be integers such that
    $x_k \geq e^{k}$ for every $k \in [Q, R] \cap \mathbb{Z}$. Then there exists
    a constant $C_{\eta} > 0$, depending only on $\eta$, such that
    \[ \sum_{k=Q}^{R} \frac{y_k}{x_k}
        \leq \frac{C_{\eta}\, (\log x_Q)^{1+\eta}}{x_Q}. \] -/)
  (proof := /-- Using the dyadic partition $I(j) \coloneq \{k \in [Q, R] \cap
      \mathbb{Z} : 2^{j} x_Q \leq x_k \leq 2^{j+1} x_Q\}$, if $k \in I(j)$ then
    $e^{k} \leq x_k \leq 2^{j+1} x_Q$, so $k \leq \log(2^{j+1} x_Q) \leq
      (j + 1) \log 2 + \log x_Q$. Hence $y_k \leq k^{\eta} \leq
      C_{\eta}^{(1)}\, (j + \log x_Q)^{\eta}$ and $\#I(j) \leq C_{\eta}^{(2)}\,
      (j + \log x_Q)$, so
      $\sum_{k \in I(j)} y_k \leq C_{\eta}^{(3)}\, (j + \log x_Q)^{1+\eta}$.
    Dividing by $2^{j} x_Q$ and summing over $j \geq 0$,
    \[ \sum_{k=Q}^{R} \frac{y_k}{x_k}
        \leq \sum_{j \geq 0} \frac{C_{\eta}^{(3)}\, (j + \log x_Q)^{1+\eta}}{2^{j} x_Q}
        \leq \frac{C_{\eta}\, (\log x_Q)^{1+\eta}}{x_Q}, \]
    where the last bound uses the finiteness of
    $\sum_{j \geq 0} (j + L)^{1+\eta}/2^{j} \ll L^{1+\eta}$ for $L \geq 1$. -/)
  (title := /-- Dyadic Exponential Bound -/)
  (latexEnv := "lemma")]
lemma sum_yx_exp_bound (η : ℝ) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℕ → ℝ) (Q R : ℕ),
        Real.exp 1 ≤ x 1 →
        Monotone x →
        (∀ k, 0 ≤ y k) →
        (∀ k, y k ≤ (k : ℝ) ^ η) →
        1 ≤ Q → Q ≤ R →
        (∀ k, Q ≤ k → k ≤ R → Real.exp (k : ℝ) ≤ x k) →
        (∑ k ∈ Finset.Icc Q R, y k / x k)
          ≤ C * (Real.log (x Q)) ^ (1 + η) / x Q := by
  sorry

--------------------------------------------------------------------------------
-- Layer 3: Structural lemma
--------------------------------------------------------------------------------

@[blueprint "lem:local-peak"
  (statement := /-- (Local peak inequality.) Fix a positive integer $d$ and a
    tuple of non-negative integers $\mathbf{w} = (w_0, \dots, w_{d-1})$ with
    $w_{d-1} \geq 1$, and let $W \coloneq \max\{w_0, \dots, w_{d-1}\}$ be as in
    \cref{def:max-weight}. Let $c \in \mathbb{R}$ with $c > 1$ satisfy
    $P_{\mathbf{w}}(c) = 0$, so that $c$ is the unique root given by
    \cref{lem:P-w-unique-positive-root}. Let $\{a_n\}_{n=1}^\infty$ be a sequence
    of positive integers with $a_n \geq 1$, and define
    $x_n \coloneq \prod_{j=0}^{d-1} a_{n - d + 1 + j}^{w_j}$ and
    $\mu_n \coloneq \log a_n / c^{n}$ for $n \in \mathbb{N}$, as well as
    $\delta_n \coloneq 1/n^{2}$. Suppose $P, Q \in \mathbb{N}$ satisfy
    $Q \geq P + d - 2$ and
    \[ \mu_{Q+1} > (1 + \delta_Q)\, \max_{P \leq k \leq Q} \mu_k. \]
    Then
    \[ \frac{(a_P\, a_{P+1}\, \cdots\, a_Q)^{W}}{x_{Q+1}}
        \leq \Bigl(\frac{1}{a_{Q+1}}\Bigr)^{1/(Q^{2}+1)}. \] -/)
  (proof := /-- Set $Q_0 \coloneq Q - d + 2 \geq P$. Since $c$ is a root of
    $P_{\mathbf{w}}$, we have $Wc^{d-1} = (c - 1)\sum_{j=0}^{d-1} w_j c^{j}$, and
    hence, by the geometric-series identity
    $\sum_{k=1}^{Q} c^{k} \leq c^{Q+1}/(c-1)$,
    \[ W \sum_{k=P}^{Q} c^{k} \leq W \sum_{k=1}^{Q} c^{k}
        \leq \frac{W c^{Q+1}}{c - 1} = c^{Q_0} \sum_{j=0}^{d-1} w_j c^{j}. \]
    Using the definitions of $x_n$ and $\mu_n$,
    \[ \log \frac{(a_P\, \cdots\, a_Q)^{W}}{x_{Q+1}}
        = W \sum_{k=P}^{Q} c^{k} \mu_k
          - \sum_{k=Q_0}^{Q+1} w_{k-Q_0}\, c^{k} \mu_k
        = \sum_{k=P}^{Q_0 - 1} W c^{k} \mu_k
          + \sum_{k=Q_0}^{Q} (W - w_{k - Q_0}) c^{k} \mu_k
          - w_{d-1}\, c^{Q+1} \mu_{Q+1}. \]
    Applying the peak assumption $\mu_k \leq \mu_{Q+1}/(1 + \delta_Q)$ to the
    first two summands (both of whose coefficients are non-negative) and
    combining with the preceding identity, one deduces
    \[ \log \frac{(a_P\, \cdots\, a_Q)^{W}}{x_{Q+1}}
        \leq \frac{-\delta_Q\, \mu_{Q+1}}{1 + \delta_Q}\, w_{d-1}\, c^{Q+1}
        \leq -\frac{c^{Q+1}\, \mu_{Q+1}}{Q^{2} + 1}. \]
    Exponentiating, and using $\log a_{Q+1} = c^{Q+1} \mu_{Q+1}$, yields
    $(a_P\, \cdots\, a_Q)^{W}/x_{Q+1} \leq a_{Q+1}^{-1/(Q^2 + 1)}$. -/)
  (title := /-- Local Peak Inequality -/)
  (latexEnv := "lemma")]
lemma local_peak (d : ℕ) (hd : 0 < d)
    (w : ℕ → ℕ) (hW : 1 ≤ w (d - 1))
    (c : ℝ) (hc_gt_one : 1 < c) (hc_root : P_w_polynomial d w c = 0)
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a (n + 1))
    (P Q : ℕ) (hP_le_Q : P ≤ Q) (hPQd : P + d ≤ Q + 2)
    (hP_ge_d : d ≤ P + 1)
    (h_peak : ∀ k : ℕ, P ≤ k → k ≤ Q →
        (1 + (1 : ℝ) / ((Q + 1) : ℝ) ^ 2) *
          (Real.log (a (k + 1)) / c ^ (k + 1))
        < Real.log (a (Q + 2)) / c ^ (Q + 2)) :
    (∏ k ∈ Finset.Icc P Q, ((a (k + 1)) : ℝ)) ^ (max_weight d w)
      / (∏ j ∈ Finset.range d, ((a (Q + 2 - (d - 1) + j)) : ℝ) ^ (w j))
      ≤ ((a (Q + 2)) : ℝ) ^ (- (1 : ℝ) / (((Q + 1) : ℝ) ^ 2 + 1)) := by
  sorry

--------------------------------------------------------------------------------
-- Layer 4: Main proposition (three-case analysis)
--------------------------------------------------------------------------------

@[blueprint "lem:prop-erdos1051"
  (statement := /-- (Main analytic proposition.) Fix a positive integer $d$ and
    a tuple of non-negative integers $\mathbf{w} = (w_0, \dots, w_{d-1})$ with
    $w_{d-1} \geq 1$; let $W \coloneq \max\{w_0, \dots, w_{d-1}\}$ be as in
    \cref{def:max-weight}. Let $c$ be the unique root in $(1, \infty)$ of
    \cref{lem:P-w-unique-positive-root}, and let $\{a_n\}_{n=1}^{\infty}$ and
    $\{b_n\}_{n=1}^{\infty}$ be sequences of positive integers with
    $\{a_n\}$ monotonically increasing. Assume there exist real numbers
    $0 < \eta < \tau$ such that $b_n \leq n^{\eta}$ and
    $a_n^{w_0} a_{n+1}^{w_1} \cdots a_{n+d-1}^{w_{d-1}} \geq n^{1+\tau}$ for all
    $n \in \mathbb{N}$, and that
    \[ \limsup_{n \to \infty} a_n^{1/c^{n}} = \infty. \]
    Set $\mu_n \coloneq \log a_n/c^{n}$,
    $x_n \coloneq a_{n - d + 1}^{w_0}\, a_{n - d + 2}^{w_1}\, \cdots\, a_{n}^{w_{d-1}}$,
    $y_n \coloneq b_{n - d + 1}$ for $n \geq d$, and
    $D_N \coloneq \prod_{k=1}^{N} a_k^{W}$. Define the tail sum
    $r_N \coloneq \sum_{n = N+1}^{\infty} y_n/x_n$. Then
    \[ \liminf_{N \to \infty} D_N\, r_N = 0. \] -/)
  (proof := /-- Let $\alpha \coloneq (\tau - \eta)/(1 + \tau) > 0$,
    $M \coloneq \lceil 2/\alpha \rceil$, and
    $A \coloneq \max\{MW + 1,\ \prod_{n=1}^{\infty}(1 + 1/n^{2}),\
      W \sup_{x \geq 1} x^{2}/c^{x}\}$.
    By \cref{lem:borel-peak-set} applied to $\delta_n = 1/n^{2}$ and
    $\mu_n = \log a_n/c^{n}$, the peak set
    $\mathcal{P} \coloneq \{m : \mu_{m+1} > (1 + \delta_m) \max_{n \leq m} \mu_n\}$
    is infinite and $\mu_{n+1} \to \infty$ along $n \in \mathcal{P}$.
    We distinguish three cases.

    \medskip \noindent \textbf{Case (A).} \emph{There exist infinitely many $N$
    such that $x_{N+1} \geq D_N^{M}$.} By \cref{lem:sum-yx-poly-bound} applied
    with $Q = N + 1$ and $R \to \infty$,
    $r_N \ll x_{N+1}^{-\alpha}$. For such $N$,
    $D_N\, r_N \ll D_N/x_{N+1}^{\alpha} \leq x_{N+1}^{1/M - \alpha}$, which tends
    to $0$ as $N \to \infty$ since $1/M \leq \alpha/2$ and $x_{N+1} \to \infty$.

    \medskip \noindent \textbf{Case (B).} \emph{$a_n \geq e^{n}$ for every $n$.}
    Let $N \in \mathcal{P}$ be large. By \cref{lem:sum-yx-exp-bound} applied
    with $Q = N + 1$ and $R \to \infty$,
    $r_N \ll (\log x_{N+1})^{1+\eta}/x_{N+1}$. \cref{lem:local-peak} applied with
    $P = 1$ and $Q = N$ gives
    $D_N/x_{N+1} = (a_1 \cdots a_N)^{W}/x_{N+1} \leq a_{N+1}^{-1/(N^{2}+1)}$.
    Combining the two estimates,
    \[ \log(D_N r_N)
       \leq -\frac{c^{N+1} \mu_{N+1}}{N^{2}+1}
            + (1+\eta) \log \log x_{N+1} + O(1). \]
    Since $x_{N+1} \leq a_{N+1}^{\sum_i w_i}$ and $\log a_{N+1} =
    c^{N+1}\mu_{N+1}$, one has $\log \log x_{N+1} \ll N + \log \mu_{N+1}$; hence
    $\log(D_N r_N) \to -\infty$ along $\mathcal{P}$ and $D_N r_N \to 0$.

    \medskip \noindent \textbf{Case (C).} \emph{Neither (A) nor (B) holds.}
    Then $x_{n+1} < D_n^{M}$ for all sufficiently large $n$ and $a_n < e^{n}$ for
    infinitely many $n$. Discarding finitely many indices and iterating
    $D_{n+1} = a_{n+1}^{W} D_n \leq D_n^{MW+1}$, we obtain $D_{n+k} \leq D_n^{A^k}$
    for large $n$ and $k \geq 1$. Take $R \in \mathcal{P}$ large enough so that
    $c^{R+1} > R + 1$ and $\mu_{R+1} > 1$; then $a_{R+1} > e^{R+1}$. Let
    $P = P(R) < R$ be the largest index with $a_P < e^{P}$; then
    $a_n \geq e^n$ for $n \in [P + 1, R + 1]$ and $D_P \leq e^{P^{2}W}$.
    Consequently $\mu_{P+k} \leq A^{k+1}$ for $k \geq 1$, in particular
    $\mu_{R+1} \leq A^{R - P + 2}$, so $R - P \to \infty$.

    Set $\mathcal{P}^{*} \coloneq \{m \in [P + d, R] : \mu_{m+1} > 1 \text{ and }
    \mu_{m+1} > (1 + \delta_m) \max_{P \leq k \leq m} \mu_k\}$. Since
    $R \in \mathcal{P}^{*}$, the set is non-empty; let
    $Q = Q(R) \coloneq \min \mathcal{P}^{*}$. The minimality of $Q$ and the
    bound $\mu_{P + d + \ell} \leq \bar\mu \prod_{j=P+d}^{P+d+\ell - 1}
    (1 + \delta_j) \leq A^{d+2}$ for $1 \leq \ell \leq Q - P - d$ yield
    $\max_{P \leq k \leq Q} \mu_k \leq A^{d + 2}$,
    $\mu_{Q+1} > (1 + \delta_Q) \max_{P \leq k \leq Q} \mu_k$, and
    $Q(R) \to \infty$.

    Splitting $D_Q r_Q = \Sigma_1(R) + \Sigma_2(R)$ where
    $\Sigma_1(R) = D_Q \sum_{k=Q+1}^{R} y_k/x_k$ and
    $\Sigma_2(R) = D_Q \sum_{k=R+1}^{\infty} y_k/x_k$:
    \begin{itemize}
    \item By \cref{lem:sum-yx-exp-bound} and \cref{lem:local-peak} (applied in the
      window $[P+1, Q]$), $\log \Sigma_1(R) \leq -c^{Q+1}/(Q^{2}+1) + O(Q^{2})$
      $\to -\infty$.
    \item By \cref{lem:sum-yx-poly-bound}, $\log \Sigma_2(R) \leq
      \log D_Q - \alpha \log x_{R+1} + O(1)$. Since $\log D_Q = O(c^{R})$ by
      $\mu_k \leq A^{d+2}$ on $[P+1, Q]$, and $\log x_{R+1} \geq c^{R+1}\mu_{R+1}$,
      \[ \log \Sigma_2(R) \leq c^{R+1}\, (-\alpha \mu_{R+1} + O(1)) \to -\infty. \]
    \end{itemize}
    Thus $D_{Q(R)} r_{Q(R)} \to 0$ along $\mathcal{P}$, completing the proof in
    Case (C).

    In all three cases $D_N r_N$ is $o(1)$ along a specific subsequence of
    indices, establishing $\liminf_{N \to \infty} D_N r_N = 0$. -/)
  (title := /-- Proposition: $\liminf_{N \to \infty} D_N r_N = 0$ -/)
  (latexEnv := "lemma")]
lemma prop_erdos1051 (d : ℕ) (hd : 0 < d)
    (w : ℕ → ℕ) (hW : 1 ≤ w (d - 1))
    (c : ℝ) (hc_gt_one : 1 < c) (hc_root : P_w_polynomial d w c = 0)
    (a b : ℕ → ℕ) (ha_pos : ∀ n, 0 < a (n + 1)) (hb_pos : ∀ n, 0 < b (n + 1))
    (ha_mono : Monotone (fun n => a (n + 1)))
    (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (hx_bound : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) ^ (1 + τ) ≤
          ∏ j ∈ Finset.range d, ((a (n + j)) : ℝ) ^ (w j))
    (h_limsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop,
        M < Real.log (a (n + 1)) / c ^ (n + 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N in Filter.atTop,
      (∏ k ∈ Finset.Icc 1 (N + 1), ((a k) : ℝ) ^ (max_weight d w)) *
        ((series_S_w d w a b)
          - ∑ n ∈ Finset.Icc 1 (N + 1),
              (b n : ℝ) /
                (∏ j ∈ Finset.range d, ((a (n + j)) : ℝ) ^ (w j))) < ε := by
  sorry_using [borel_peak_set, sum_yx_poly_bound, sum_yx_exp_bound, local_peak]

--------------------------------------------------------------------------------
-- Layer 5: Target theorems
--------------------------------------------------------------------------------

@[blueprint "thm:erdos1051-gen"
  (statement := /-- (Theorem 1.2 of the paper: generalised irrationality.)
    Fix a positive integer $d$ and a tuple of non-negative integers
    $\mathbf{w} = (w_0, w_1, \dots, w_{d-1})$ with $w_{d-1} \geq 1$. Let
    $W \coloneq \max\{w_0, \dots, w_{d-1}\}$ be as in \cref{def:max-weight} and
    let $c \in \mathbb{R}$ be the unique positive root of
    \cref{lem:P-w-unique-positive-root} satisfying $c > 1$ and
    $P_{\mathbf{w}}(c) = 0$. Let $\{a_n\}_{n=1}^{\infty}$ and
    $\{b_n\}_{n=1}^{\infty}$ be sequences of positive integers with
    $\{a_n\}$ monotonically increasing. Assume there exist real numbers
    $0 < \eta < \tau$ such that
    \[ b_n \leq n^{\eta},
        \qquad a_n^{w_0}\, a_{n+1}^{w_1}\, \cdots\, a_{n+d-1}^{w_{d-1}} \geq n^{1+\tau}, \]
    for every $n \in \mathbb{N}$, and assume moreover that
    \[ \limsup_{n \to \infty} a_n^{1/c^{n}} = \infty. \]
    Then the infinite sum $S_{\mathbf{w}}(\{a_n\}, \{b_n\})$ of
    \cref{def:series-S-w} is irrational. -/)
  (proof := /-- Invoke \cref{lem:P-w-unique-positive-root} to confirm that $c$ is
    the well-defined unique root of $P_{\mathbf{w}}$ in $(1, \infty)$, so the
    hypotheses are consistent with the polynomial identity
    $(c - 1)\sum_{j=0}^{d-1} w_j c^{j} = W c^{d-1}$.

    Define $z_n \coloneq 0$ for $1 \leq n \leq d - 1$ and, for $n \geq d$,
    \[ z_n \coloneq \frac{b_{n - d + 1}}{a_{n-d+1}^{w_0}\, a_{n-d+2}^{w_1}\, \cdots\,
      a_{n}^{w_{d-1}}}
        = \frac{y_n}{x_n}, \]
    where $x_n$ and $y_n$ are the shifted quantities from \cref{lem:prop-erdos1051}.
    Each $z_n$ is a non-negative rational number with $z_n > 0$ for $n \geq d$,
    and the series $\sum_{n=1}^{\infty} z_n$ equals
    $S_{\mathbf{w}}(\{a_n\}, \{b_n\})$ by a shift of index.
    Setting $D_N \coloneq \prod_{k=1}^{N} a_k^{W} \in \mathbb{N}$, for every
    $N \geq d$ each of $x_d, \dots, x_N$ divides $D_N$, so
    $D_N \sum_{n=1}^{N} z_n = D_N (y_d/x_d + \cdots + y_N/x_N) \in \mathbb{Z}$.

    Applying \cref{lem:prop-erdos1051} to the shifted sequences, we obtain
    $\liminf_{N \to \infty} D_N (S - \sum_{n=1}^{N} z_n) = 0$, hence for every
    $\varepsilon > 0$ there are infinitely many $N$ with $D_N\, r_N < \varepsilon$.
    The Mahler criterion (\cref{lem:mahler-criterion}) applied to
    $\{z_n\}$ and $\{D_N\}$ then yields that $\sum z_n$, and therefore
    $S_{\mathbf{w}}(\{a_n\}, \{b_n\})$, is irrational. -/)
  (title := /-- Generalised Irrationality Theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_gen (d : ℕ) (hd : 0 < d)
    (w : ℕ → ℕ) (hW : 1 ≤ w (d - 1))
    (c : ℝ) (hc_gt_one : 1 < c) (hc_root : P_w_polynomial d w c = 0)
    (a b : ℕ → ℕ) (ha_pos : ∀ n, 0 < a (n + 1)) (hb_pos : ∀ n, 0 < b (n + 1))
    (ha_mono : Monotone (fun n => a (n + 1)))
    (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (hx_bound : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) ^ (1 + τ) ≤
          ∏ j ∈ Finset.range d, ((a (n + j)) : ℝ) ^ (w j))
    (h_limsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop,
        M < Real.log (a (n + 1)) / c ^ (n + 1)) :
    Irrational (series_S_w d w a b) := by
  sorry_using [P_w_unique_positive_root, prop_erdos1051, mahler_criterion]

@[blueprint "thm:erdos1051-sharp-T1"
  (statement := /-- (Theorem 1.1(1) of the paper: sharp positive statement.)
    Fix a positive integer $d$ and let $\psi > 1$ be a real number satisfying
    $\psi^{d} = \psi^{d-1} + 1$. Let $\{a_n\}_{n=1}^{\infty}$ be a monotonically
    increasing sequence of positive integers (i.e.,
    $a_n \leq a_{n+1}$ for all $n$) with
    \[ \lim_{n \to \infty} a_n^{1/\psi^{n}} = \infty. \]
    Then the infinite sum
    \[ \sum_{n=1}^{\infty} \frac{1}{a_n\, a_{n+1}\, \cdots\, a_{n+d-1}} \]
    is irrational. -/)
  (proof := /-- Take $\mathbf{w} = (1, 1, \dots, 1)$ of length $d$; then
    $W = \max_j w_j = 1$ and the polynomial $P_{\mathbf{w}}$ of
    \cref{def:P-w-polynomial} simplifies, via the geometric identity
    $\sum_{j=0}^{d-1} x^{j} = (x^{d} - 1)/(x - 1)$ on $x \neq 1$, to
    $P_{\mathbf{w}}(x) = x^{d} - x^{d-1} - 1$. Hence the equation
    $\psi^{d} = \psi^{d-1} + 1$ is precisely $P_{\mathbf{w}}(\psi) = 0$.
    Under this choice, the weighted series $S_{\mathbf{w}}(\{a_n\}, \{1\})$ of
    \cref{def:series-S-w} equals $\sum_{n=1}^{\infty} 1/(a_n\, \cdots\, a_{n+d-1})$.

    The hypothesis $\lim_{n \to \infty} a_n^{1/\psi^{n}} = \infty$ implies in
    particular $\limsup_{n \to \infty} a_n^{1/\psi^{n}} = \infty$, and shows
    that $a_n \geq n^{3}$ for all sufficiently large $n$. Modifying the first
    finitely many values of $\{a_n\}$ if necessary --- a change that affects
    $S$ only by a rational correction and hence preserves irrationality --- we
    may assume that $a_n \geq n^{3}$ for every $n \in \mathbb{N}$. Then with
    $\eta \coloneq 1/2$ and $\tau \coloneq 1$ we have $b_n = 1 \leq n^{\eta}$
    and $a_n^{w_0} \cdots a_{n+d-1}^{w_{d-1}} \geq a_n \geq n^{1+\tau}$ for every
    $n \in \mathbb{N}$.

    All the hypotheses of \cref{thm:erdos1051-gen} are now satisfied, and we
    conclude that $S_{\mathbf{w}}(\{a_n\}, \{1\})$ is irrational. -/)
  (title := /-- Sharp Irrationality (Positive Part) -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_T1 (d : ℕ) (hd : 0 < d)
    (ψ : ℝ) (hψ : 1 < ψ) (hψ_eq : ψ ^ d = ψ ^ (d - 1) + 1)
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a (n + 1))
    (ha_mono : Monotone (fun n => a (n + 1)))
    (h_lim : Filter.Tendsto
              (fun n : ℕ => (a (n + 1) : ℝ) ^ ((ψ ^ (n + 1))⁻¹))
              Filter.atTop Filter.atTop) :
    Irrational (series_S_w d (fun _ => 1) a (fun _ => 1)) := by
  sorry_using [erdos1051_gen]

@[blueprint "lem:lm-negative"
  (statement := /-- (Nested-interval covering lemma, Lemma 4.1 of the paper.)
    Fix a positive integer $d$ and a tuple of non-negative integers
    $\mathbf{w} = (w_0, \dots, w_{d-1})$ with $w_{d-1} \geq 1$. Let
    $\{\beta_n\}_{n=1}^{\infty}$ and $\{\gamma_n\}_{n=1}^{\infty}$ be
    monotonically increasing sequences of positive integers such that
    $\beta_n \leq \gamma_n$ for every $n \in \mathbb{N}$,
    \[ \sum_{n=1}^{\infty} \frac{1}{\beta_n^{w_0}\, \beta_{n+1}^{w_1}\, \cdots\,
        \beta_{n+d-1}^{w_{d-1}}} < \infty, \qquad
       \lim_{n \to \infty} \frac{\beta_n}{\gamma_n} = 0, \]
    and
    \[ \lim_{n \to \infty}
         \Bigl(\frac{\beta_n}{\gamma_{n+1}}\Bigr)^{\!w_0}
         \cdots
         \Bigl(\frac{\beta_{n+d-2}}{\gamma_{n+d-1}}\Bigr)^{\!w_{d-2}}
         \Bigl(\frac{\beta_{n+d-1}}{\beta_{n+d}}\Bigr)^{\!w_{d-1}}
         \beta_{n+d-1} = \infty. \]
    Then there exists a sequence $\{a_n\}_{n=1}^{\infty}$ of positive integers
    with $\beta_n \leq a_n \leq \gamma_n$ for every $n$ and such that the sum
    $S_{\mathbf{w}}(\{a_n\}, \{1\}_{n=1}^{\infty})$ of \cref{def:series-S-w} is
    rational. -/)
  (proof := /-- Set $J_n \coloneq [\beta_n, \gamma_n] \cap \mathbb{N}$. It
    suffices to establish that there exists $M \in \mathbb{N}$ such that, for
    every $N \geq M$ and every choice of $a_n \in J_n$ with $1 \leq n \leq N$,
    the closed interval
    \[ \bigl[S(a_1, \dots, a_N, \gamma_{N+1}, \gamma_{N+2}, \dots),\
       S(a_1, \dots, a_N, \beta_{N+1}, \beta_{N+2}, \dots)\bigr] \]
    is exactly the union of the intervals
    \[ \bigl[S(a_1, \dots, a_N, a_{N+1}, \gamma_{N+2}, \gamma_{N+3}, \dots),\
       S(a_1, \dots, a_N, a_{N+1}, \beta_{N+2}, \beta_{N+3}, \dots)\bigr] \]
    taken over $a_{N+1} \in J_{N+1}$. Granting this, the total set of achievable
    sums is the union over $a_1 \in J_1, \dots, a_M \in J_M$ of the
    finitely many outer intervals, hence a finite union of non-degenerate closed
    intervals; in particular it contains a rational number, which can then be
    realised as $S_{\mathbf{w}}(\{a_n\}, \{1\})$ by an inductive choice of
    $a_{M+1}, a_{M+2}, \dots$ nested inside the shrinking intervals (whose
    lengths tend to zero by the first summability hypothesis).

    To prove the covering property, it suffices to show that, for all
    sufficiently large $N$ and every choice of $a_1, \dots, a_{N+1}$ with
    $a_{N+1} \neq \gamma_{N+1}$,
    \[ S(a_1, \dots, a_{N+1}, \gamma_{N+2}, \gamma_{N+3}, \dots)
        \leq S(a_1, \dots, a_N, a_{N+1} + 1, \beta_{N+2}, \beta_{N+3}, \dots). \]
    For $n \geq N + 2$ the term of the left series is at most the corresponding
    term of the right series because $\gamma_k \geq \beta_k$. For
    $N - d + 4 \leq n \leq N + 1$ the inequality holds for all sufficiently
    large $N$ because $w_{d-1} \geq 1$ and
    $\beta_{n+d-1}/\gamma_{n+d-1} \to 0$. Thus only the two terms with index
    $n = N - d + 2$ and $n = N - d + 3$ may violate the pointwise bound, and
    their sum inequality reduces, after rearranging, to the inequality
    \[ \Bigl(\frac{a_{N-d+2}}{a_{N-d+3}}\Bigr)^{\!w_0}
        \cdots
        \Bigl(\frac{a_N}{a_{N+1}}\Bigr)^{\!w_{d-2}}
        \Bigl(\frac{a_{N+1}}{\beta_{N+2}}\Bigr)^{\!w_{d-1}}\! a_{N+1}
        \geq a_{N+1}\,\frac{1 - (a_{N+1}/(a_{N+1}+1))^{w_{d-1}}}
          {(a_{N+1}/(a_{N+1}+1))^{w_{d-2}} - (\beta_{N+2}/\gamma_{N+2})^{w_{d-1}}}. \]
    The right-hand side is bounded above by a constant depending only on
    $\mathbf{w}$, since
    $\lim_{x \to \infty} x(1 - (x/(x+1))^{w_{d-1}}) = w_{d-1}$ and
    $\beta_{n}/\gamma_{n} \to 0$. The left-hand side is bounded below by the
    growth quantity whose divergence to infinity is assumed in the third
    hypothesis. Hence for all sufficiently large $N$ the required inequality
    holds, completing the proof. -/)
  (title := /-- Nested-Interval Covering Lemma -/)
  (latexEnv := "lemma")]
lemma lm_negative (d : ℕ) (hd : 0 < d)
    (w : ℕ → ℕ) (hW : 1 ≤ w (d - 1))
    (β γ : ℕ → ℕ)
    (hβ_pos : ∀ n, 0 < β (n + 1)) (hγ_pos : ∀ n, 0 < γ (n + 1))
    (hβ_mono : Monotone (fun n => β (n + 1)))
    (hγ_mono : Monotone (fun n => γ (n + 1)))
    (hβγ : ∀ n, β (n + 1) ≤ γ (n + 1))
    (h_sum : Summable (fun n : ℕ =>
        (1 : ℝ) /
          (∏ j ∈ Finset.range d, ((β (n + 1 + j)) : ℝ) ^ (w j))))
    (h_ratio : Filter.Tendsto
        (fun n : ℕ => (β (n + 1) : ℝ) / (γ (n + 1) : ℝ))
        Filter.atTop (nhds 0))
    (h_cond_limit : Filter.Tendsto
        (fun n : ℕ =>
          (∏ j ∈ Finset.range (d - 1),
             ((β (n + 1 + j) : ℝ) / (γ (n + 2 + j) : ℝ)) ^ (w j))
          * ((β (n + d) : ℝ) / (β (n + d + 1) : ℝ)) ^ (w (d - 1))
          * (β (n + d) : ℝ))
        Filter.atTop Filter.atTop) :
    ∃ a : ℕ → ℕ,
      (∀ n, β (n + 1) ≤ a (n + 1) ∧ a (n + 1) ≤ γ (n + 1))
      ∧ ¬ Irrational (series_S_w d w a (fun _ => 1)) := by
  sorry

@[blueprint "thm:erdos1051-sharp-T2"
  (statement := /-- (Theorem 1.1(2) of the paper: sharp negative statement.)
    Fix a positive integer $d$ and let $\psi > 1$ be a real number satisfying
    $\psi^{d} = \psi^{d-1} + 1$. For every real number $C \in (1, \infty)$ there
    exists a strictly increasing sequence of positive integers
    $\{a_n\}_{n=1}^{\infty}$ with
    \[ \lim_{n \to \infty} a_n^{1/\psi^{n}} = C \]
    such that the infinite sum $\sum_{n=1}^{\infty} 1/(a_n\, a_{n+1}\, \cdots\,
      a_{n+d-1})$ is rational. -/)
  (proof := /-- Take $\mathbf{w} = (1, 1, \dots, 1)$ of length $d$, so that
    $W = 1$; using the geometric identity $\sum_{j=0}^{d-1} x^{j}
      = (x^{d} - 1)/(x - 1)$ on $x \neq 1$, the polynomial $P_{\mathbf{w}}$ of
    \cref{def:P-w-polynomial} simplifies to $P_{\mathbf{w}}(x) = x^{d} - x^{d-1}
      - 1$. Hence the hypothesis $\psi^{d} = \psi^{d-1} + 1$ is equivalent to
    $P_{\mathbf{w}}(\psi) = 0$. Choose
    \[ \beta_n \coloneq \lfloor C^{\psi^{n} + n^{2} + 1} \rfloor, \qquad
       \gamma_n \coloneq \lfloor C^{\psi^{n} + n^{2} + n} \rfloor \]
    for $n \in \mathbb{N}$. These are monotonically increasing sequences of
    positive integers satisfying $\beta_n \leq \gamma_n$ for every $n$. The
    summability condition
    $\sum_n 1/(\beta_n \beta_{n+1} \cdots \beta_{n+d-1}) < \infty$ follows from
    the fact that the denominator grows at least like $C^{c\, \psi^{n}}$ for
    some $c > 0$. The ratio condition $\lim \beta_n/\gamma_n = 0$ is immediate.

    For $\mathbf{w} = (1, \dots, 1)$ and the given sequences, the limit in the
    third hypothesis of \cref{lem:lm-negative} simplifies, using
    $(\psi - 1)\sum_{j=0}^{d-1}\psi^{j} = \psi^{d-1}$ (equivalent to
    $\psi^{d} = \psi^{d-1} + 1$), to
    \[ C^{\sum_{j=0}^{d-1}(\psi^{n+j} - \psi^{n+j+1}) + \psi^{n+d-1}
         + n^{2} + O(n)}
        = C^{n^{2} + O(n)}, \]
    which tends to $\infty$.

    \cref{lem:lm-negative} therefore provides a sequence $\{a_n\}$ of positive
    integers with $\beta_n \leq a_n \leq \gamma_n$ for every $n$ and
    $S_{\mathbf{w}}(\{a_n\}, \{1\}) \in \mathbb{Q}$. By construction,
    $C^{\psi^{n}} \leq a_n \leq C^{\psi^{n} + n^{2} + n}$ for all large $n$, and
    consequently $\lim_{n \to \infty} a_n^{1/\psi^{n}} = C$.

    Finally, $\gamma_n < \beta_{n+1}$ for all $n$ large enough, so $\{a_n\}$ is
    strictly increasing from some index onward. Modifying finitely many initial
    terms --- say, setting $a_n \coloneq n$ for the finitely many indices for
    which strict monotonicity fails --- yields a strictly increasing sequence
    with the same growth rate $\lim a_n^{1/\psi^{n}} = C$ and the same sum
    (up to a rational correction, hence still rational). -/)
  (title := /-- Sharp Irrationality (Negative Part) -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_T2 (d : ℕ) (hd : 0 < d)
    (ψ : ℝ) (hψ : 1 < ψ) (hψ_eq : ψ ^ d = ψ ^ (d - 1) + 1)
    (C : ℝ) (hC : 1 < C) :
    ∃ a : ℕ → ℕ,
      (∀ n, 0 < a (n + 1))
      ∧ (StrictMono (fun n => a (n + 1)))
      ∧ Filter.Tendsto
          (fun n : ℕ => (a (n + 1) : ℝ) ^ ((ψ ^ (n + 1))⁻¹))
          Filter.atTop (nhds C)
      ∧ ¬ Irrational (series_S_w d (fun _ => 1) a (fun _ => 1)) := by
  sorry_using [lm_negative]

@[blueprint "thm:erdos1051-question"
  (statement := /-- (Erdős–Graham 1051 problem book question, 1980.) Let
    $\{a_n\}_{n=1}^{\infty}$ be a strictly increasing sequence of positive
    integers such that
    \[ \liminf_{n \to \infty} a_n^{1/2^{n}} > 1. \]
    Then the infinite sum
    \[ \sum_{n=1}^{\infty} \frac{1}{a_n\, a_{n+1}} \]
    is irrational. -/)
  (proof := /-- Specialise \cref{thm:erdos1051-sharp-T1} to $d = 2$; the defining
    equation $\psi^{2} = \psi + 1$ yields $\psi = (1 + \sqrt{5})/2$, the golden
    ratio, which satisfies $1 < \psi < 2$. By \cref{lem:grow-rate-boost} applied
    with $\theta = \psi$ and $\vartheta = 2$, the hypothesis
    $\liminf_{n \to \infty} a_n^{1/2^{n}} > 1$ implies
    $\lim_{n \to \infty} a_n^{1/\psi^{n}} = \infty$. Since $\{a_n\}$ is strictly
    increasing it is in particular monotonically increasing, so all hypotheses of
    \cref{thm:erdos1051-sharp-T1} at $d = 2$ are satisfied, and we conclude that
    $\sum_{n=1}^{\infty} 1/(a_n a_{n+1})$ is irrational. -/)
  (title := /-- Erdős–Graham Problem 1051 (Original Question) -/)
  (latexEnv := "theorem")]
theorem erdos1051_question
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a (n + 1))
    (ha_mono : StrictMono (fun n => a (n + 1)))
    (h_liminf : 1 < Filter.atTop.liminf
                    (fun n : ℕ =>
                      (a (n + 1) : ℝ) ^ (((2 : ℝ) ^ (n + 1))⁻¹))) :
    Irrational (series_S_w 2 (fun _ => 1) a (fun _ => 1)) := by
  sorry_using [erdos1051_sharp_T1, grow_rate_boost]
