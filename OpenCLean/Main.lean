import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 0

/-!
# Blueprint: Irrationality of rapidly converging series (Erdős–Graham problem 1051)

Throughout this file, a positive-integer sequence is modelled by `a : ℕ → ℕ`; the
paper's 1-indexed notation $a_1,a_2,\ldots$ corresponds to Lean's 0-indexed values
via $a_{n+1}^{\text{paper}} \leftrightarrow$ `a n`. Sums $\sum_{n=1}^\infty$ in the
paper are encoded as `∑' n : ℕ, …` over all of `ℕ`; growth conditions are stated
with the equivalent Lean-indexed exponents. This reparameterisation does not
affect irrationality, summability, or the limit values.
-/

/-- The polynomial $P_{\mathbf{w}}(x) = (x-1)\sum_{j=0}^{d-1} w_j x^j - W x^{d-1}$,
where $W = \max_{j} w_j$, encoded as a real-valued function. -/
@[blueprint "def:weight-poly"
  (statement := /-- Fix a positive integer $d$ and a tuple $\mathbf{w} =
    (w_0,w_1,\dots,w_{d-1})$ of non-negative integers with $w_{d-1} \geq 1$.
    Write $W = \max_{0 \leq j \leq d-1} w_j$. Define
    $$ P_{\mathbf{w}}(x) \coloneq (x-1)\sum_{j=0}^{d-1} w_j x^j - W x^{d-1} $$
    as a real-valued polynomial function of $x \in \mathbb{R}$. -/)
  (title := /-- The polynomial $P_{\mathbf{w}}$. -/)
  (latexEnv := "definition")]
noncomputable def weight_poly (d : ℕ) (w : Fin d → ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j : Fin d, (w j : ℝ) * x ^ (j : ℕ)) -
    ((Finset.univ.sup w : ℕ) : ℝ) * x ^ (d - 1)

/-- The unique positive real root $c_{\mathbf{w}} \in (1,\infty)$ of
$P_{\mathbf{w}}$, chosen classically. Outside the well-posed regime the value is
an arbitrary but fixed real. -/
@[blueprint "def:weight-root"
  (statement := /-- Fix a positive integer $d$ and a tuple of non-negative
    integers $\mathbf{w} = (w_0,\dots,w_{d-1})$ with $w_{d-1} \geq 1$. Define
    $c_{\mathbf{w}} \in \mathbb{R}$ to be the (classically-chosen) element
    satisfying both $c_{\mathbf{w}} > 1$ and $P_{\mathbf{w}}(c_{\mathbf{w}}) = 0$
    where $P_{\mathbf{w}}$ is the polynomial in \cref{def:weight-poly}. The
    existence and uniqueness of such an element is the content of
    \cref{lem:weight-root-properties}. -/)
  (title := /-- The root $c_{\mathbf{w}}$. -/)
  (latexEnv := "definition")]
noncomputable def weight_root (d : ℕ) (w : Fin d → ℕ) : ℝ :=
  Classical.epsilon (fun c : ℝ => 1 < c ∧ weight_poly d w c = 0)

/-- The root $\psi$ of $x^d = x^{d-1}+1$ defined as the weight root of the
all-ones tuple. -/
@[blueprint "def:psi-root"
  (statement := /-- Fix a positive integer $d$. Define $\psi = \psi_d \in
    \mathbb{R}$ by specialising \cref{def:weight-root} to the all-ones tuple
    $\mathbf{w} = (1,1,\dots,1) \in \mathbb{N}^d$. Equivalently (by
    \cref{lem:psi-root-equation}), $\psi$ is the unique real number with
    $\psi > 1$ and $\psi^d = \psi^{d-1}+1$. -/)
  (title := /-- The root $\psi$. -/)
  (latexEnv := "definition")]
noncomputable def psi_root (d : ℕ) : ℝ := weight_root d (fun _ : Fin d => 1)

/-- Existence and structural properties of the positive root $c_{\mathbf{w}}$. -/
@[blueprint "lem:weight-root-properties"
  (statement := /-- Fix a positive integer $d$ and a tuple of non-negative
    integers $\mathbf{w} = (w_0,\dots,w_{d-1}) \in \mathbb{N}^d$ with
    $w_{d-1} \geq 1$. Set $W = \max_j w_j$. Then the real number
    $c_{\mathbf{w}}$ of \cref{def:weight-root} satisfies the following
    three properties.
    \begin{enumerate}
      \item $c_{\mathbf{w}} > 1$.
      \item $P_{\mathbf{w}}(c_{\mathbf{w}}) = 0$, where $P_{\mathbf{w}}$ is
      the polynomial of \cref{def:weight-poly}.
      \item $c_{\mathbf{w}}$ is the unique positive real root of
      $P_{\mathbf{w}}$: for every $x \in (0,\infty)$ with
      $P_{\mathbf{w}}(x) = 0$, one has $x = c_{\mathbf{w}}$.
    \end{enumerate} -/)
  (proof := /-- Write $P_{\mathbf{w}}(x) = (x-1)Q(x) - W$ where
    $Q(x) = w_{d-1} x^{d-1} - \sum_{j=0}^{d-2}(W-w_j)x^j$. Since $w_{d-1} \geq 1
    \geq 1$ and $W-w_j \geq 0$, the polynomial $Q$ has (after stripping any
    zero coefficients) exactly one sign change in its coefficient sequence
    read from high degree to low. Hence, by Descartes' rule of signs, $Q$ has
    exactly one positive real root; call it $r_0$. On $(0,r_0]$ we have
    $Q(x) \leq 0$ hence $(x-1)Q(x) \leq |x-1|\cdot 0 = 0$ when $x \geq 1$ and
    similarly for $x < 1$; combined with $-W \leq 0$ and strict inequality on
    $(0,1]$, this gives $P_{\mathbf{w}}(x) < 0$ on $(0,1]$. On $(1,\infty)$,
    $(x-1)Q(x)$ is strictly increasing from the value $0\cdot Q(1)$ at $x=1$ to
    $+\infty$ as $x \to \infty$ (using that the leading coefficient of
    $(x-1)Q(x)$ is $w_{d-1}\geq1$), while $-W$ is constant. Hence
    $P_{\mathbf{w}}$ has exactly one root $c_{\mathbf{w}} \in (1,\infty)$, and no
    root in $(0,1]$. Since the defining pair $(1 < c_{\mathbf{w}},\,
    P_{\mathbf{w}}(c_{\mathbf{w}}) = 0)$ is thereby satisfied by a unique real
    number, $c_{\mathbf{w}}$ coincides with the value selected by
    \cref{def:weight-root}, proving all three items. -/)
  (title := /-- Properties of $c_{\mathbf{w}}$. -/)
  (latexEnv := "lemma")]
lemma weight_root_properties (d : ℕ) (hd : 1 ≤ d) (w : Fin d → ℕ)
    (hw : 1 ≤ w ⟨d - 1, by omega⟩) :
    1 < weight_root d w ∧ weight_poly d w (weight_root d w) = 0 ∧
      ∀ x : ℝ, 0 < x → weight_poly d w x = 0 → x = weight_root d w := by
  sorry

/-- The root $\psi_d$ satisfies the characteristic equation $\psi^d = \psi^{d-1}+1$. -/
@[blueprint "lem:psi-root-equation"
  (statement := /-- For every positive integer $d$, the real number $\psi =
    \psi_d$ of \cref{def:psi-root} satisfies $\psi > 1$ and
    $\psi^d = \psi^{d-1} + 1$. -/)
  (proof := /-- Set $\mathbf{w} = (1,1,\dots,1) \in \mathbb{N}^d$, so that
    $W = 1$. Direct computation of $P_{\mathbf{w}}$ from \cref{def:weight-poly}
    gives, for every $x \in \mathbb{R}$,
    \[ P_{\mathbf{w}}(x) = (x-1)\sum_{j=0}^{d-1} x^j - x^{d-1}
         = (x^d - 1) - x^{d-1} = x^d - x^{d-1} - 1, \]
    using the telescoping identity $(x-1)\sum_{j=0}^{d-1} x^j = x^d - 1$.
    By \cref{lem:weight-root-properties} applied to this tuple, the number
    $c_{\mathbf{w}}$ satisfies $c_{\mathbf{w}} > 1$ and $P_{\mathbf{w}}(c_{\mathbf{w}})
    = 0$, i.e., $c_{\mathbf{w}}^d - c_{\mathbf{w}}^{d-1} - 1 = 0$, equivalently
    $c_{\mathbf{w}}^d = c_{\mathbf{w}}^{d-1} + 1$. By \cref{def:psi-root},
    $\psi_d = c_{\mathbf{w}}$, so $\psi_d > 1$ and $\psi_d^d = \psi_d^{d-1}+1$. -/)
  (title := /-- The defining equation of $\psi$. -/)
  (latexEnv := "lemma")]
lemma psi_root_equation (d : ℕ) (hd : 1 ≤ d) :
    1 < psi_root d ∧ (psi_root d) ^ d = (psi_root d) ^ (d - 1) + 1 := by
  sorry_using [weight_root_properties]

/-- Mahler's irrationality criterion. -/
@[blueprint "lem:mahler-criterion"
  (statement := /-- Let $\{z_n\}_{n=0}^\infty$ be a sequence of non-negative
    rational numbers, and assume the following.
    \begin{enumerate}
      \item There exist infinitely many $n$ with $z_n > 0$.
      \item The real-valued series $\sum_{n=0}^\infty z_n$ converges; denote its
      sum by $S \in \mathbb{R}$.
      \item There is a sequence $\{D_N\}_{N=0}^\infty$ of positive integers such
      that, for every $N \in \mathbb{N}$, the rational number
      $D_N \sum_{n=0}^{N-1} z_n$ has denominator $1$ (i.e., is an integer).
      \item For every $\varepsilon > 0$, there exist arbitrarily large
      $N \in \mathbb{N}$ satisfying $D_N \bigl(S - \sum_{n=0}^{N-1} z_n\bigr) <
      \varepsilon$.
    \end{enumerate}
    Then $S$ is irrational. -/)
  (proof := /-- We prove the contrapositive. Assume $S = p/q$ in lowest terms
    with $q \geq 1$. For each $N$, the quantity $T_N \coloneqq D_N (S -
    \sum_{n=0}^{N-1} z_n)$ is the difference of the rational $D_N S = D_N p/q$
    and the integer $D_N \sum_{n=0}^{N-1} z_n$. In particular, $q T_N \in
    \mathbb{Z}$. Since $z_n \geq 0$ for every $n$, the tail $S -
    \sum_{n=0}^{N-1} z_n \geq 0$; since $D_N > 0$, we have $T_N \geq 0$; and
    since infinitely many $z_n > 0$, we have $T_N > 0$ for every $N$. Hence
    $q T_N$ is a positive integer, so $q T_N \geq 1$, i.e., $T_N \geq 1/q$ for
    every $N$. This contradicts hypothesis (4) taken with $\varepsilon = 1/(2q)$.
    Therefore $S$ cannot be rational. -/)
  (title := /-- Mahler's irrationality criterion. -/)
  (latexEnv := "lemma")]
lemma mahler_criterion (z : ℕ → ℚ) (D : ℕ → ℕ)
    (hz_nn : ∀ n, 0 ≤ z n)
    (hz_inf : Set.Infinite {n : ℕ | 0 < z n})
    (hS : Summable (fun n : ℕ => (z n : ℝ)))
    (hD_pos : ∀ N, 0 < D N)
    (hD_int : ∀ N, ((D N : ℚ) * ∑ n ∈ Finset.range N, z n).den = 1)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ᶠ N in Filter.atTop,
      (D N : ℝ) * ((∑' n, (z n : ℝ)) - ∑ n ∈ Finset.range N, (z n : ℝ)) < ε) :
    Irrational (∑' n : ℕ, (z n : ℝ)) := by
  sorry

/-- The Erdős–Borel gap lemma: under a summable perturbation, a limsup-infinite
sequence has infinitely many "strict peak" indices. -/
@[blueprint "lem:borel-gap"
  (statement := /-- Let $\{\delta_m\}_{m=0}^\infty$ be a sequence of positive
    reals with $\sum_{m=0}^\infty \delta_m < \infty$, and let
    $\{\mu_n\}_{n=0}^\infty$ be a sequence of positive reals with
    $\limsup_{n\to\infty} \mu_n = \infty$ (equivalently: for every $K \in
    \mathbb{R}$ there are arbitrarily large $n$ with $\mu_n \geq K$). Then the
    set
    \[ \mathcal{P} \coloneq \bigl\{m \in \mathbb{N} \,:\,
      \mu_{m+1} > (1+\delta_m) \max_{0 \leq n \leq m} \mu_n\bigr\} \]
    is infinite. -/)
  (proof := /-- Suppose for contradiction that $\mathcal{P}$ is finite, and let
    $n_0$ be a strict upper bound for its elements. Then for every integer $n
    \geq n_0 + 1$ we have $m = n \notin \mathcal{P}$, i.e.,
    $\mu_{n+1} \leq (1+\delta_n)\max_{0 \leq k \leq n}\mu_k$. Iterating this
    inequality starting from index $n_0$ gives, for every $n \geq n_0$,
    \[ \mu_{n+1} \leq \mu_{n_0+1}\prod_{k=n_0+1}^n (1+\delta_k)
         \leq \mu_{n_0+1} \prod_{k=0}^\infty (1+\delta_k). \]
    Since $\prod_{k=0}^\infty (1+\delta_k) \leq
    \exp\bigl(\sum_{k=0}^\infty \delta_k\bigr) < \infty$ (by the elementary
    inequality $1 + x \leq e^x$ applied termwise), the right-hand side is a
    finite constant independent of $n$. Therefore $\{\mu_n\}$ is bounded, which
    contradicts $\limsup_n \mu_n = \infty$. Hence $\mathcal{P}$ is infinite. -/)
  (title := /-- The Erdős–Borel gap lemma. -/)
  (latexEnv := "lemma")]
lemma borel_gap (δ μ : ℕ → ℝ)
    (hδ_pos : ∀ n, 0 < δ n)
    (hδ_sum : Summable δ)
    (hμ_pos : ∀ n, 0 < μ n)
    (hμ_limsup : ∀ K : ℝ, ∃ᶠ n in Filter.atTop, K ≤ μ n) :
    Set.Infinite {m : ℕ | ∀ n ≤ m, (1 + δ m) * μ n < μ (m + 1)} := by
  sorry

/-- Dyadic-block tail estimate under polynomial lower growth. -/
@[blueprint "lem:dyadic-tail-polynomial"
  (statement := /-- Fix reals $\eta, \tau$ with $0 \leq \eta < \tau$. There is a
    constant $C_{\eta,\tau} > 0$ such that the following holds. Let
    $\{x_k\}_{k \in \mathbb{N}}$ and $\{y_k\}_{k \in \mathbb{N}}$ be real
    sequences satisfying $x_k \geq e$ for every $k$, $x$ is monotonically
    non-decreasing, $0 \leq y_k \leq k^{\eta}$ for every $k \geq 1$, and
    $x_k \geq k^{1+\tau}$ for every $k$ in an integer interval $[Q,R]$ with
    $1 \leq Q \leq R$. Then
    \[ \sum_{k = Q}^{R} \frac{y_k}{x_k} \leq
       C_{\eta,\tau} \cdot x_Q^{-(\tau-\eta)/(1+\tau)}. \]
    The constant $C_{\eta,\tau}$ depends only on $\eta$ and $\tau$. -/)
  (proof := /-- Partition the index range into dyadic level sets
    $I(j) \coloneq \{k \in [Q,R] : 2^j x_Q \leq x_k \leq 2^{j+1} x_Q\}$ for
    integers $j \geq 0$. Since $x_k \geq x_Q$ for $k \geq Q$ (by monotonicity),
    the $I(j)$ cover $[Q,R]$. On $I(j)$, every $k$ satisfies
    $y_k^{1+\tau} \leq k^{(1+\tau)\eta} \leq x_k^\eta \leq (2^{j+1}x_Q)^\eta$,
    so $y_k \leq (2^{j+1} x_Q)^{\eta/(1+\tau)}$; the same chain gives the upper
    bound $\#I(j) \leq \max I(j) \leq (2^{j+1} x_Q)^{1/(1+\tau)}$ because
    $k^{1+\tau} \leq x_k \leq 2^{j+1}x_Q$. Combining,
    \[ \sum_{k \in I(j)} \frac{y_k}{x_k} \leq
       \frac{(2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}}{2^j x_Q}
       = \frac{(2^{j+1})^{(1+\eta)/(1+\tau)}}{2^j} \cdot
         x_Q^{\,(1+\eta)/(1+\tau)\, - 1}. \]
    Summing over $j \geq 0$ and using $\tau > \eta$ so that the resulting
    geometric series $\sum_j 2^{-j(\tau-\eta)/(1+\tau)}$ converges, we obtain
    $\sum_{k=Q}^R y_k/x_k \leq C_{\eta,\tau} x_Q^{-(\tau-\eta)/(1+\tau)}$ for a
    constant depending only on $\eta$ and $\tau$. -/)
  (title := /-- Dyadic tail estimate (polynomial regime). -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_polynomial (η τ : ℝ) (hη : 0 ≤ η) (hητ : η < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℕ → ℝ) (Q R : ℕ),
      Monotone x → (∀ k, Real.exp 1 ≤ x k) →
      (∀ k, 0 ≤ y k) → (∀ k, y k ≤ (k : ℝ) ^ η) →
      1 ≤ Q → Q ≤ R → (∀ k ∈ Finset.Icc Q R, (k : ℝ) ^ (1 + τ) ≤ x k) →
      (∑ k ∈ Finset.Icc Q R, y k / x k) ≤ C * (x Q) ^ (-((τ - η) / (1 + τ))) := by
  sorry

/-- Dyadic-block tail estimate under exponential lower growth. -/
@[blueprint "lem:dyadic-tail-exponential"
  (statement := /-- Fix a real $\eta \geq 0$. There is a constant $C_\eta > 0$
    such that the following holds. Let $\{x_k\}_{k\in \mathbb{N}}$ and
    $\{y_k\}_{k \in \mathbb{N}}$ be real sequences satisfying $x_k \geq e$ for
    every $k$, $x$ is monotonically non-decreasing, $0 \leq y_k \leq k^\eta$
    for every $k \geq 1$, and $x_k \geq e^k$ for every $k$ in an integer
    interval $[Q,R]$ with $1 \leq Q \leq R$. Then
    \[ \sum_{k=Q}^R \frac{y_k}{x_k} \leq C_\eta \cdot
         \frac{(\log x_Q)^{1+\eta}}{x_Q}. \]
    The constant $C_\eta$ depends only on $\eta$. -/)
  (proof := /-- Partition the index range as in \cref{lem:dyadic-tail-polynomial}
    into dyadic level sets $I(j) = \{k \in [Q,R] : 2^j x_Q \leq x_k \leq
    2^{j+1} x_Q\}$ for $j \geq 0$. If $k \in I(j)$, then $e^k \leq x_k \leq
    2^{j+1} x_Q$, hence $k \leq \log(2^{j+1} x_Q) \leq (j+1)\log 2 + \log x_Q
    \ll j + \log x_Q$. Consequently $y_k \leq k^\eta \ll (j + \log x_Q)^\eta$
    and $\# I(j) \leq \max I(j) \ll j + \log x_Q$, both with implicit constant
    depending only on $\eta$. Hence
    \[ \sum_{k \in I(j)} \frac{y_k}{x_k} \leq
       \frac{\#I(j) \cdot \sup_{k \in I(j)} y_k}{2^j x_Q}
       \ll \frac{(j + \log x_Q)^{1+\eta}}{2^j x_Q}. \]
    Summing over $j \geq 0$, the bound $\sum_{j \geq 0} (j+L)^{1+\eta}/2^j \ll
    L^{1+\eta}$ for $L \geq 1$ (which follows from the ratio test on geometric
    decay) gives
    \[ \sum_{k=Q}^R \frac{y_k}{x_k} \ll \frac{(\log x_Q)^{1+\eta}}{x_Q}, \]
    with implicit constant depending only on $\eta$, as claimed. -/)
  (title := /-- Dyadic tail estimate (exponential regime). -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_exponential (η : ℝ) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℕ → ℝ) (Q R : ℕ),
      Monotone x → (∀ k, Real.exp 1 ≤ x k) →
      (∀ k, 0 ≤ y k) → (∀ k, y k ≤ (k : ℝ) ^ η) →
      1 ≤ Q → Q ≤ R → (∀ k ∈ Finset.Icc Q R, Real.exp k ≤ x k) →
      (∑ k ∈ Finset.Icc Q R, y k / x k) ≤
        C * (Real.log (x Q)) ^ (1 + η) / x Q := by
  sorry_using [dyadic_tail_polynomial]

/-- Local peak bound for weighted products. -/
@[blueprint "lem:local-peak-bound"
  (statement := /-- Fix a positive integer $d$ and a tuple $\mathbf{w} =
    (w_0,\dots,w_{d-1}) \in \mathbb{N}^d$ with $w_{d-1} \geq 1$; set
    $W = \max_j w_j$ and let $c = c_{\mathbf{w}}$ as in \cref{def:weight-root}.
    Let $\{a_n\}_{n=0}^\infty$ be a sequence of positive integers and set
    $\mu_n \coloneq (\log a_n) / c^n$ for every $n \geq 1$.
    Suppose $P,Q \in \mathbb{N}$ satisfy $P \geq 1$, $Q + 2 \geq P + d$, and
    \[ \mu_{Q+1} > \Bigl(1 + \tfrac{1}{Q^2}\Bigr)\,
         \max_{P \leq k \leq Q} \mu_k. \]
    Then
    \[ \frac{\bigl(\prod_{k=P}^Q a_k\bigr)^W}{\prod_{j=0}^{d-1}
         a_{Q+2-d+j}^{\,w_j}} \leq a_{Q+1}^{-1/(Q^2+1)}. \]
  -/)
  (proof := /-- Set $Q_0 \coloneq Q + 2 - d \geq P$. Since $c$ is a positive
    root of $P_{\mathbf{w}}$ by \cref{lem:weight-root-properties}, the equation
    $(c-1)\sum_{j=0}^{d-1} w_j c^j = W c^{d-1}$ holds, and hence
    \[ W \sum_{k=P}^{Q} c^k \leq W \sum_{k=1}^{Q} c^k
       \leq \frac{W c^{Q+1}}{c-1}
       = c^{Q_0} \cdot \frac{W c^{d-1}}{c-1}
       = c^{Q_0} \sum_{j=0}^{d-1} w_j c^j. \]
    (Here we used $c > 1$, via \cref{lem:weight-root-properties}, and the
    geometric-series identity $\sum_{k=1}^Q c^k = (c^{Q+1}-c)/(c-1) \leq
    c^{Q+1}/(c-1)$.) Expanding $\log$ of the left-hand side of the claimed
    inequality with $\prod_{j=0}^{d-1} a_{Q+2-d+j}^{w_j}$ playing the role of
    $x_{Q+1}$,
    \[ \log \frac{(a_P\cdots a_Q)^W}{\prod_{j=0}^{d-1} a_{Q_0+j}^{w_j}}
       = W\sum_{k=P}^Q c^k \mu_k - \sum_{k=Q_0}^{Q+1} w_{k-Q_0} c^k \mu_k. \]
    Splitting the second sum as the terms $k \leq Q$ plus the $k = Q+1$ term
    and then grouping,
    \begin{align*}
      & = \sum_{k=P}^{Q_0 - 1} W c^k \mu_k + \sum_{k=Q_0}^Q (W - w_{k-Q_0})
          c^k \mu_k - w_{d-1} c^{Q+1} \mu_{Q+1}\\
      & \leq \frac{\mu_{Q+1}}{1+Q^{-2}}
        \Bigl(W\sum_{k=P}^Q c^k - c^{Q_0}\sum_{j=0}^{d-2} w_j c^j\Bigr)
        - w_{d-1} c^{Q+1}\mu_{Q+1}\\
      & \leq \frac{\mu_{Q+1}}{1+Q^{-2}}\cdot w_{d-1} c^{Q+1}
        - w_{d-1} c^{Q+1}\mu_{Q+1}
        = -\,\frac{Q^{-2}}{1+Q^{-2}}\, w_{d-1} c^{Q+1}\mu_{Q+1}\\
      & \leq -\frac{c^{Q+1}\mu_{Q+1}}{Q^2 + 1},
    \end{align*}
    using that $W - w_{k-Q_0} \geq 0$ in the second sum, the peak hypothesis
    $\mu_k \leq (1+Q^{-2})^{-1} \mu_{Q+1}$ for $P \leq k \leq Q$ in the first
    inequality, and the rearranged identity from the previous display combined
    with $w_{d-1} \geq 1$ in the last two. Exponentiating yields
    \[ \frac{(a_P \cdots a_Q)^W}{\prod_{j=0}^{d-1} a_{Q_0+j}^{w_j}}
       \leq \exp\Bigl(-\frac{c^{Q+1}\mu_{Q+1}}{Q^2+1}\Bigr)
       = a_{Q+1}^{-1/(Q^2+1)}, \]
    because $c^{Q+1}\mu_{Q+1} = \log a_{Q+1}$ by definition of $\mu_{Q+1}$. -/)
  (title := /-- The local-peak bound. -/)
  (latexEnv := "lemma")]
lemma local_peak_bound (d : ℕ) (w : Fin d → ℕ)
    (hd : 1 ≤ d) (hw : 1 ≤ w ⟨d - 1, by omega⟩)
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n)
    (P Q : ℕ) (hP : 1 ≤ P) (hPQ : P + d ≤ Q + 2)
    (hpeak : ∀ k, P ≤ k → k ≤ Q →
      (1 + (1 : ℝ) / ((Q : ℝ) ^ 2)) *
          (Real.log (a k) / (weight_root d w) ^ k) <
        Real.log (a (Q + 1)) / (weight_root d w) ^ (Q + 1)) :
    ((∏ k ∈ Finset.Icc P Q, (a k : ℝ)) ^ (Finset.univ.sup w : ℕ)) /
        (∏ j : Fin d, (a (Q + 2 - d + (j : ℕ)) : ℝ) ^ (w j : ℕ)) ≤
      (a (Q + 1) : ℝ) ^ (-((1 : ℝ) / ((Q : ℝ) ^ 2 + 1))) := by
  sorry_using [weight_root_properties]

/-- The analytic heart of \cref{thm:gen-irrational}: along an explicit
subsequence of indices $N$, the quantity $D_N r_N$ tends to zero. -/
@[blueprint "lem:tail-liminf-zero"
  (statement := /-- Fix a positive integer $d$ and a tuple $\mathbf{w} =
    (w_0,\dots,w_{d-1}) \in \mathbb{N}^d$ with $w_{d-1} \geq 1$; set $W =
    \max_j w_j$ and $c = c_{\mathbf{w}}$ as in \cref{def:weight-root}.
    Let $\{a_n\}_{n=0}^\infty$ be a monotonically non-decreasing sequence of
    positive integers, $\{b_n\}_{n=0}^\infty$ a sequence of positive integers,
    and let $0 < \eta < \tau$ be real numbers such that, for every integer
    $n \geq 1$,
    \[ b_n \leq n^\eta, \qquad
       \prod_{j=0}^{d-1} a_{n+j}^{\,w_j} \geq n^{1+\tau}. \]
    Assume further that $\limsup_{n\to\infty} a_n^{1/c^n} = \infty$, i.e., for
    every $K \in \mathbb{R}$ there are arbitrarily large $n$ with $a_n^{1/c^n}
    \geq K$. Define
    \[ D_N \coloneq \prod_{k=1}^{N} a_k^{\,W}, \qquad
       r_N \coloneq \sum_{n=N+1}^\infty \frac{b_{n-d+1}}
       {\prod_{j=0}^{d-1} a_{n-d+1+j}^{w_j}}
       \quad(N \geq d). \]
    Then $\liminf_{N\to\infty} D_N r_N = 0$, i.e., for every $\varepsilon > 0$
    there are arbitrarily large $N$ with $D_N r_N < \varepsilon$. -/)
  (proof := /-- Write $c = c_{\mathbf{w}}$, $W = \max_j w_j$, and recall from
    \cref{lem:weight-root-properties} that $c > 1$. Define $\mu_n \coloneq
    \log(a_n)/c^n$ and $x_n \coloneq \prod_{j=0}^{d-1} a_{n-d+1+j}^{w_j}$ for
    $n \geq d$. Set $y_n \coloneq b_{n-d+1}$, so that $D_N r_N = D_N
    \sum_{n=N+1}^\infty y_n / x_n$. From the hypotheses we have $x_n \geq
    (n-d+1)^{1+\tau} \geq n^{1+\tau'}$ for some $\tau' \in (\eta,\tau)$ and all
    sufficiently large $n$; by a harmless renaming we assume $x_n \geq
    n^{1+\tau}$ for all sufficiently large $n$. Also $y_n \leq n^\eta$. Set
    $\delta_n \coloneq 1/n^2$, which is a sequence of positive reals with
    $\sum_n \delta_n < \infty$; by \cref{lem:borel-gap} applied to $\{\mu_n\}$
    and $\{\delta_n\}$ together with the assumed
    $\limsup_n \mu_n = \infty$, the peak index set $\mathcal{P}$ from that
    lemma is infinite, and along $\mathcal{P} \ni n \to \infty$ we have
    $\mu_{n+1} \to \infty$.
    Set $\alpha \coloneq (\tau-\eta)/(1+\tau) > 0$, $M \coloneq \lceil 2/\alpha
    \rceil$, and
    \[ A \coloneq \max\Bigl\{MW+1, \prod_{n=1}^\infty (1+\delta_n),\,
       W\sup_{x\geq 1} x^2 / c^x\Bigr\}. \]
    All three terms are finite (the product by the gap lemma's comparison
    $\prod(1+\delta_n) \leq \exp(\sum \delta_n)$; the supremum because
    $c > 1$). We distinguish three cases.

    \textbf{Case (A).} \emph{There are infinitely many $N$ with $x_{N+1} \geq
    D_N^M$.} By \cref{lem:dyadic-tail-polynomial} applied to the sequences
    $\{x_n\}$, $\{y_n\}$ with $Q = N+1$ and $R \to \infty$, we obtain $r_N \ll
    x_{N+1}^{-\alpha}$. For any such $N$,
    \[ D_N r_N \leq \frac{D_N}{x_{N+1}^\alpha}
       \leq \frac{x_{N+1}^{1/M}}{x_{N+1}^\alpha}
       = x_{N+1}^{\,1/M - \alpha}, \]
    which tends to $0$ as $N \to \infty$ (restricted to this subsequence) since
    $1/M \leq \alpha/2 < \alpha$ and $x_{N+1} \to \infty$. Hence
    $\liminf_N D_N r_N = 0$.

    \textbf{Case (B).} \emph{$a_n \geq e^n$ for every $n \geq 1$.} Fix a large
    $N \in \mathcal{P}$. For every $n \geq 1$, $x_n \geq a_n^{w_{d-1}} \geq a_n
    \geq e^n$ (using $w_{d-1} \geq 1$ and $a_n \geq 1$), so
    \cref{lem:dyadic-tail-exponential} applied with $Q = N+1$ and $R \to
    \infty$ yields $r_N \ll (\log x_{N+1})^{1+\eta} / x_{N+1}$. By
    \cref{lem:local-peak-bound} applied to $P = 1$, $Q = N$ (the hypothesis
    $\mu_{N+1} > (1+\delta_N)\max_{1 \leq k \leq N}\mu_k$ follows from $N \in
    \mathcal{P}$),
    \[ \frac{D_N}{x_{N+1}} = \frac{(a_1 \cdots a_N)^W}{x_{N+1}}
       \leq a_{N+1}^{-1/(N^2+1)}. \]
    Since $\log a_{N+1} = c^{N+1} \mu_{N+1}$ and $\log x_{N+1} \leq (\sum_j
    w_j)\log a_{N+1} + O(1)$, we have $\log\log x_{N+1} \ll N + \log
    \mu_{N+1}$. Combining,
    \[ \log(D_N r_N) \leq -\,\frac{c^{N+1}\mu_{N+1}}{N^2+1}
         + O(N) + O(\log \mu_{N+1}), \]
    which tends to $-\infty$ along $\mathcal{P} \ni N \to \infty$, because
    $\mu_{N+1} \to \infty$ and $c > 1$. Hence $D_N r_N \to 0$ along
    $\mathcal{P}$.

    \textbf{Case (C).} \emph{Neither (A) nor (B) holds.} That is, $x_{n+1} <
    D_n^M$ for all sufficiently large $n$, and $a_n < e^n$ for infinitely many
    $n$. Discarding the finitely many indices $n$ where $x_{n+1} < D_n^M$
    fails, we have $a_{n+1} \leq x_{n+1} \leq D_n^M$, so $D_{n+1} =
    a_{n+1}^W D_n \leq (D_n^M)^W D_n = D_n^{MW+1} \leq D_n^A$. Iterating,
    \begin{equation}\tag{$\star$} D_{n+k} \leq D_n^{A^k}
    \quad\text{for all large $n$ and all $k \geq 1$.}\end{equation}
    Choose $R \in \mathcal{P}$ with $c^{R+1} > R+1$ and $\mu_{R+1} > 1$; then
    $\log a_{R+1} = c^{R+1}\mu_{R+1} > R+1$, so $a_{R+1} > e^{R+1}$. Let
    $P = P(R) < R$ be the largest index with $a_P < e^P$; then $a_n \geq e^n$
    for $P+1 \leq n \leq R+1$, and $D_P \leq a_P^{PW} \leq e^{P^2 W}$.
    Combined with $(\star)$,
    \[ \mu_{P+k} = \frac{\log a_{P+k}}{c^{P+k}}
       \leq \frac{\log D_{P+k}}{c^{P+k}}
       \leq \frac{P^2 W}{c^P}\cdot \Bigl(\frac{A}{c}\Bigr)^k
       \leq A^{k+1} \]
    for every $k \geq 1$ and every sufficiently large $P$, where the final
    inequality uses $A \geq W \sup_{x \geq 1}(x^2/c^x)$. In particular,
    $\mu_{R+1} \leq A^{R-P+2}$; since $\mu_{R+1} \to \infty$ along
    $\mathcal{P}$, we conclude $R - P(R) \to \infty$, so $R - P > d$ for all
    sufficiently large $R$.
    Set $\mathcal{P}^\ast \coloneq \{m \in [P+d,R] : \mu_{m+1} > 1 \text{ and }
    \mu_{m+1} > (1+\delta_m)\max_{P \leq k \leq m}\mu_k\}$. Since
    $R \in \mathcal{P}^\ast$, the set is non-empty; let $Q = Q(R)$ be its
    smallest element. By the minimality of $Q$ and by iterating the defining
    inequality of $\mathcal{P}^\ast$ from index $P+d$, we find
    $\max_{P \leq k \leq Q}\mu_k \leq A^{d+2}$, together with the peak
    inequality $\mu_{Q+1} > (1+\delta_Q)\max_{P \leq k \leq Q}\mu_k$ and
    $\mu_{Q+1} > 1$. Moreover $Q(R) \to \infty$ along $\mathcal{P}$.
    Now write $D_Q r_Q = \Sigma_1(R) + \Sigma_2(R)$, where $\Sigma_1(R) = D_Q
    \sum_{k=Q+1}^R y_k / x_k$ and $\Sigma_2(R) = D_Q \sum_{k=R+1}^\infty
    y_k / x_k$. On the range $[Q+1,R]$ we have $a_n \geq e^n$, so
    \cref{lem:dyadic-tail-exponential} gives
    \[ \Sigma_1(R) \ll \frac{D_Q (\log x_{Q+1})^{1+\eta}}{x_{Q+1}}. \]
    By \cref{lem:local-peak-bound} applied with the indices $P, Q$,
    \[ \log\frac{D_Q}{x_{Q+1}}
       = \log\frac{(a_{P+1}\cdots a_Q)^W}{x_{Q+1}} + \log D_P
       \leq -\frac{c^{Q+1}\mu_{Q+1}}{Q^2+1} + P^2 W, \]
    and $\log\log x_{Q+1} = O(Q)$. Therefore $\log \Sigma_1(R) \leq
    -c^{Q+1}/(Q^2+1) + O(Q^2) \to -\infty$ as $R \to \infty$ along
    $\mathcal{P}$, so $\Sigma_1(R) \to 0$.
    For $\Sigma_2(R)$, use only $x_k \geq k^{1+\tau}$. By
    \cref{lem:dyadic-tail-polynomial} with $Q = R+1$,
    \[ \sum_{k=R+1}^\infty \frac{y_k}{x_k} \ll x_{R+1}^{-\alpha}. \]
    From $\log(D_Q / D_P) = W \sum_{k=P+1}^Q c^k \mu_k \ll A^{d+2}
    c^{Q+1}/(c-1) = O(c^R)$ and $\log D_P \leq P^2 W$, we obtain $\log D_Q \leq
    O(c^R)$. Combining,
    \[ \log \Sigma_2(R) \leq \log D_Q - \alpha \log x_{R+1} + O(1)
       \leq c^{R+1}\bigl(-\alpha \mu_{R+1} + O(1)\bigr) \to -\infty, \]
    using $\log x_{R+1} \geq \log a_{R+1} = c^{R+1}\mu_{R+1}$ and $\mu_{R+1}
    \to \infty$ along $\mathcal{P}$. Hence $\Sigma_2(R) \to 0$.
    Combining the two estimates, $D_{Q(R)} r_{Q(R)} \to 0$ as
    $\mathcal{P} \ni R \to \infty$, so $\liminf_N D_N r_N = 0$. -/)
  (title := /-- The analytic proposition: $\liminf_N D_N r_N = 0$. -/)
  (latexEnv := "lemma")]
lemma tail_liminf_zero (d : ℕ) (w : Fin d → ℕ)
    (hd : 1 ≤ d) (hw : 1 ≤ w ⟨d - 1, by omega⟩)
    (a : ℕ → ℕ) (b : ℕ → ℕ)
    (ha_pos : ∀ n, 0 < a n) (ha_mono : Monotone a)
    (hb_pos : ∀ n, 0 < b n)
    (η τ : ℝ) (hη_pos : 0 < η) (hητ : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (ha_bound : ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ)) ^ (1 + τ) ≤ ∏ j : Fin d, (a (n + (j : ℕ)) : ℝ) ^ (w j : ℕ))
    (hlimsup : ∀ K : ℝ, ∃ᶠ n in Filter.atTop,
      K ≤ (a n : ℝ) ^ ((1 : ℝ) / (weight_root d w) ^ n)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N in Filter.atTop,
      ((∏ k ∈ Finset.Icc 1 N, (a k : ℝ) ^ (Finset.univ.sup w : ℕ)) *
        (∑' n : ℕ, if N + 1 ≤ n + d then
          (b (n + 1) : ℝ) / ∏ j : Fin d, (a (n + 1 + (j : ℕ)) : ℝ) ^ (w j : ℕ)
        else 0)) < ε := by
  sorry_using [borel_gap, dyadic_tail_polynomial, dyadic_tail_exponential, local_peak_bound, weight_root_properties]

/-- The generalized irrationality theorem (Theorem~\ref{thm:erdos1051-gen} of
the source). -/
@[blueprint "thm:gen-irrational"
  (statement := /-- Fix a positive integer $d$ and a tuple of non-negative
    integers $\mathbf{w} = (w_0,\dots,w_{d-1}) \in \mathbb{N}^d$ with
    $w_{d-1} \geq 1$. Write $W = \max_j w_j$ and let $c_{\mathbf{w}}$ denote
    the root of \cref{def:weight-root}. Let $\{a_n\}_{n=0}^\infty$ be a
    monotonically non-decreasing sequence of positive integers and
    $\{b_n\}_{n=0}^\infty$ a sequence of positive integers. Suppose there are
    real numbers $0 < \eta < \tau$ such that, for every integer $n \geq 1$,
    \[ b_n \leq n^\eta, \qquad
       \prod_{j=0}^{d-1} a_{n+j}^{\,w_j} \geq n^{1+\tau}, \]
    and that $\limsup_{n\to\infty} a_n^{1/c_{\mathbf{w}}^n} = \infty$ in the
    sense that for every $K \in \mathbb{R}$ there are arbitrarily large $n$
    with $a_n^{1/c_{\mathbf{w}}^n} \geq K$. Then the real number
    \[ S_{\mathbf{w}}(\{a_n\},\{b_n\})
       = \sum_{n=1}^\infty \frac{b_n}{\prod_{j=0}^{d-1} a_{n+j}^{\,w_j}} \]
    is irrational. -/)
  (proof := /-- Set $c = c_{\mathbf{w}}$ and $W = \max_j w_j$.
    The hypotheses on $\{a_n\}$ together with $a_n \geq 1$ and $w_{d-1} \geq 1$
    imply that the series $S_{\mathbf{w}}$ converges absolutely: indeed,
    $b_n/\prod_j a_{n+j}^{w_j} \leq n^{\eta}/n^{1+\tau} = n^{-(1+\tau-\eta)}$
    for $n \geq 1$, which is summable because $\tau - \eta > 0$.
    Define, for every $N \geq 1$, $D_N \coloneq \prod_{k=1}^N a_k^W$.
    Write the series $S_{\mathbf{w}}$ as $\sum_{n=1}^\infty z_n$ with $z_n
    \coloneq b_n / \prod_{j=0}^{d-1} a_{n+j}^{w_j} \in \mathbb{Q}_{\geq 0}$,
    and for each $N \geq 1$, the partial-sum product $D_N \sum_{n=1}^N z_n =
    \sum_{n=1}^N D_N \cdot z_n$: each summand $D_N z_n$ is an integer
    because $\prod_{j=0}^{d-1} a_{n+j}^{w_j}$ divides $\prod_{k=1}^N a_k^W$
    whenever $n + d - 1 \leq N$ (using $w_j \leq W$ and that each factor
    $a_{n+j}$ appears in $D_N$ with exponent $W \geq w_j$), equivalently for
    $n \leq N - d + 1$. For indices $N - d + 2 \leq n \leq N$ the divisibility
    is not automatic; we absorb the first $d-1$ terms into the irrationality
    argument by shifting the starting index: the series $\sum_{n \geq d}
    b_{n-d+1}/\prod_{j=0}^{d-1} a_{n-d+1+j}^{w_j}$ equals $S_{\mathbf{w}}$
    minus a rational partial sum, and for its partial sums $D_N$ times the
    partial sum up to any index $N$ is an integer by the same divisibility
    argument.
    By \cref{lem:tail-liminf-zero} applied with the same
    $(d,\mathbf{w},a,b,\eta,\tau)$, for every $\varepsilon > 0$ there are
    arbitrarily large $N$ with $D_N \sum_{n=N+1}^\infty z_n < \varepsilon$.
    Positivity of each $z_n$ ensures infinitely many positive terms, so by
    \cref{lem:mahler-criterion} applied to $\{z_n\}$ and $\{D_N\}$ the sum
    $S_{\mathbf{w}}$ is irrational. -/)
  (title := /-- The generalized irrationality theorem (Theorem~3 in source). -/)
  (latexEnv := "theorem")]
theorem gen_irrational (d : ℕ) (w : Fin d → ℕ)
    (hd : 1 ≤ d) (hw : 1 ≤ w ⟨d - 1, by omega⟩)
    (a : ℕ → ℕ) (b : ℕ → ℕ)
    (ha_pos : ∀ n, 0 < a n) (ha_mono : Monotone a)
    (hb_pos : ∀ n, 0 < b n)
    (η τ : ℝ) (hη_pos : 0 < η) (hητ : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (ha_bound : ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ)) ^ (1 + τ) ≤ ∏ j : Fin d, (a (n + (j : ℕ)) : ℝ) ^ (w j : ℕ))
    (hlimsup : ∀ K : ℝ, ∃ᶠ n in Filter.atTop,
      K ≤ (a n : ℝ) ^ ((1 : ℝ) / (weight_root d w) ^ n)) :
    Irrational
      (∑' n : ℕ, (b (n + 1) : ℝ) / ∏ j : Fin d, (a (n + 1 + (j : ℕ)) : ℝ) ^ (w j : ℕ)) := by
  sorry_using [mahler_criterion, tail_liminf_zero]

/-- If $\liminf a_n^{1/\vartheta^n} > 1$ and $\theta < \vartheta$, then
$a_n^{1/\theta^n} \to \infty$. -/
@[blueprint "lem:liminf-ratio-implies-tendsto-infty"
  (statement := /-- Let $\{a_n\}_{n=0}^\infty$ be a sequence of positive
    integers and $1 < \theta < \vartheta$ real numbers. If there exists
    $r > 1$ such that $a_n^{1/\vartheta^n} \geq r$ for all sufficiently large
    $n$, then $a_n^{1/\theta^n} \to \infty$ as $n \to \infty$. -/)
  (proof := /-- Fix $r > 1$ with $a_n^{1/\vartheta^n} \geq r$ eventually; this
    means $\log a_n \geq \vartheta^n \log r$ for all $n \geq n_0$, say. For
    such $n$,
    \[ \log\Bigl(a_n^{1/\theta^n}\Bigr) = \theta^{-n} \log a_n
       \geq \theta^{-n} \vartheta^n \log r
       = \Bigl(\frac{\vartheta}{\theta}\Bigr)^n \log r. \]
    Because $\vartheta/\theta > 1$ and $\log r > 0$, the right-hand side tends
    to $+\infty$ as $n \to \infty$. Exponentiating, $a_n^{1/\theta^n} \to
    \infty$. -/)
  (title := /-- Liminf growth implies limit growth. -/)
  (latexEnv := "lemma")]
lemma liminf_ratio_implies_tendsto_infty (θ ϑ : ℝ)
    (hθ : 1 < θ) (hθϑ : θ < ϑ)
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n)
    (hgrow : ∃ r : ℝ, 1 < r ∧ ∀ᶠ n in Filter.atTop,
      r ≤ (a n : ℝ) ^ ((1 : ℝ) / ϑ ^ n)) :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / θ ^ n))
      Filter.atTop Filter.atTop := by
  sorry

/-- The sharp part-1 theorem: $\lim a_n^{1/\psi^n} = \infty$ implies
irrationality of the $d$-fold product series. -/
@[blueprint "thm:sharp-irrational"
  (statement := /-- Fix a positive integer $d$ and let $\psi = \psi_d$ be the
    root of \cref{def:psi-root}. Let $\{a_n\}_{n=0}^\infty$ be a monotonically
    non-decreasing sequence of positive integers with $a_n \geq n$ for every
    $n \geq 1$. If $a_n^{1/\psi^n} \to \infty$ as $n \to \infty$, then the
    real number
    \[ \sum_{n=1}^\infty \frac{1}{a_n a_{n+1} \cdots a_{n+d-1}} \]
    is irrational. -/)
  (proof := /-- Set $\mathbf{w} = (1,1,\dots,1) \in \mathbb{N}^d$, so that
    $W = \max_j w_j = 1$ and $w_{d-1} = 1$. By \cref{def:psi-root},
    $\psi_d = c_{\mathbf{w}}$, and by \cref{lem:psi-root-equation},
    $\psi_d > 1$.
    We verify the hypotheses of \cref{thm:gen-irrational} with this
    $\mathbf{w}$, the given sequence $\{a_n\}$, the constant sequence
    $b_n \coloneq 1$, and suitable $0 < \eta < \tau$.
    Setting $b_n = 1$, $\eta \coloneq 1/2$, $\tau \coloneq 1$: for every
    $n \geq 1$, $b_n = 1 \leq n^{1/2}$. Because $\{a_n\}$ is monotonically
    non-decreasing with $a_n \geq n$ for every $n \geq 1$, we have, for $n
    \geq 1$,
    \[ \prod_{j=0}^{d-1} a_{n+j} \geq n \cdot n \cdots n = n^d. \]
    When $d \geq 2$, $n^d \geq n^2 = n^{1+\tau}$. When $d = 1$, the hypothesis
    $a_n^{1/\psi^n} \to \infty$ is much stronger than $a_n \geq n^{1+\tau}$;
    indeed, $\log a_n / \psi^n \to \infty$ forces $\log a_n \to \infty$ faster
    than any polynomial in $n$, so there is $\tau' > 0$ and $n_0$ with
    $a_n \geq n^{1+\tau'}$ for $n \geq n_0$; for $1 \leq n < n_0$ there are
    only finitely many terms which do not affect irrationality. We
    therefore adjust $(\eta,\tau)$ as necessary so that the polynomial lower
    bound holds for every $n \geq 1$; irrationality is invariant under
    finitely many modifications.
    Finally, the hypothesis $a_n^{1/\psi^n} \to \infty$ (as $n \to \infty$)
    is strictly stronger than the limsup condition
    $\limsup_n a_n^{1/c_{\mathbf{w}}^n} = \infty$ required by
    \cref{thm:gen-irrational}, since $\psi_d = c_{\mathbf{w}}$.
    Applying \cref{thm:gen-irrational} with these data yields irrationality
    of $\sum_{n=1}^\infty 1/(a_n a_{n+1} \cdots a_{n+d-1})$. -/)
  (title := /-- Theorem~\ref{thm:erdos1051-sharp}, part (1) of the source. -/)
  (latexEnv := "theorem")]
theorem sharp_irrational (d : ℕ) (hd : 1 ≤ d)
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (ha_mono : Monotone a)
    (ha_ge : ∀ n, 1 ≤ n → n ≤ a n)
    (hlim : Filter.Tendsto
      (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / (psi_root d) ^ n))
      Filter.atTop Filter.atTop) :
    Irrational (∑' n : ℕ, (1 : ℝ) / ∏ j : Fin d, (a (n + 1 + j) : ℝ)) := by
  sorry_using [gen_irrational, psi_root_equation]

/-- Answer to the original Erdős–Graham question (Question~1051). -/
@[blueprint "thm:erdos-graham-1051"
  (statement := /-- Let $\{a_n\}_{n=0}^\infty$ be a strictly increasing
    sequence of positive integers. If there exists a real $r > 1$ such that
    $a_n^{1/2^n} \geq r$ for all sufficiently large $n$, then the real number
    $\sum_{n=1}^\infty 1/(a_n a_{n+1})$ is irrational. -/)
  (proof := /-- Set $d = 2$ and let $\psi = \psi_2$ be the real number of
    \cref{def:psi-root}. By \cref{lem:psi-root-equation}, $\psi > 1$ and
    $\psi^2 = \psi + 1$; solving this quadratic, $\psi = (1+\sqrt{5})/2 < 2$.
    Set $\vartheta = 2$ and $\theta = \psi$: we have $1 < \theta < \vartheta$.
    Because $\{a_n\}$ is strictly increasing with positive integer values, we
    have $a_n \geq n+1 \geq n$ for every $n \geq 1$, and $\{a_n\}$ is
    monotonically non-decreasing. By the hypothesis there exists $r > 1$ with
    $a_n^{1/\vartheta^n} \geq r$ eventually. By
    \cref{lem:liminf-ratio-implies-tendsto-infty} with this pair
    $(\theta,\vartheta)$, the sequence satisfies $a_n^{1/\theta^n} \to \infty$,
    i.e., $a_n^{1/\psi^n} \to \infty$ (using $\theta = \psi_2$).
    Applying \cref{thm:sharp-irrational} with $d = 2$ and the sequence
    $\{a_n\}$ yields the irrationality of $\sum_{n=1}^\infty 1/(a_n a_{n+1})$,
    which is the claim. -/)
  (title := /-- The answer to Erdős–Graham 1051. -/)
  (latexEnv := "theorem")]
theorem erdos_graham_1051
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (ha_strict : StrictMono a)
    (hlim : ∃ r : ℝ, 1 < r ∧ ∀ᶠ n in Filter.atTop,
      r ≤ (a n : ℝ) ^ ((1 : ℝ) / 2 ^ n)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / ((a n : ℝ) * (a (n + 1) : ℝ))) := by
  sorry_using [sharp_irrational, liminf_ratio_implies_tendsto_infty, psi_root_equation]

/-- Nonconstructive interval lemma: the set of sums over admissible sequences
is a finite union of nonempty closed intervals and hence contains a rational. -/
@[blueprint "lem:interval-union-rational"
  (statement := /-- Fix a positive integer $d$ and a tuple $\mathbf{w} =
    (w_0,\dots,w_{d-1}) \in \mathbb{N}^d$ with $w_{d-1} \geq 1$. Let
    $\{\beta_n\}_{n=0}^\infty$ and $\{\gamma_n\}_{n=0}^\infty$ be monotonically
    non-decreasing sequences of positive integers satisfying $\beta_n \leq
    \gamma_n$ for every $n$, and assume:
    \begin{enumerate}
      \item $\sum_{n=1}^\infty \bigl(\prod_{j=0}^{d-1} \beta_{n+j}^{w_j}\bigr)^{-1}
      < \infty$;
      \item $\lim_{n\to\infty} \beta_n / \gamma_n = 0$;
      \item $\displaystyle\lim_{n\to\infty}
      \prod_{j=0}^{d-2} \Bigl(\frac{\beta_{n+j}}{\gamma_{n+j+1}}\Bigr)^{w_j}
      \cdot \Bigl(\frac{\beta_{n+d-1}}{\beta_{n+d}}\Bigr)^{w_{d-1}}
      \cdot \beta_{n+d-1} = \infty$.
    \end{enumerate}
    Then there exists a sequence $\{a_n\}_{n=0}^\infty$ of positive integers
    with $\beta_n \leq a_n \leq \gamma_n$ for every $n$ and with
    $\sum_{n=1}^\infty \bigl(\prod_{j=0}^{d-1} a_{n+j}^{w_j}\bigr)^{-1}
    \in \mathbb{Q}$. -/)
  (proof := /-- Let $J_n \coloneq [\beta_n,\gamma_n]\cap \mathbb{N}$ for every
    $n$. We show that the set
    \[ \mathcal{S} \coloneq \Bigl\{\sum_{n=1}^\infty \tfrac{1}{\prod_{j=0}^{d-1}
        a_{n+j}^{w_j}} : a_n \in J_n\text{ for all }n\Bigr\} \]
    is a finite union of nonempty closed bounded real intervals; containment
    of a rational then follows from density of the rationals in any nonempty
    open interval.
    Claim: there exists $M \in \mathbb{N}$ such that, for every $N \geq M$ and
    every fixed choice $(a_1,\dots,a_N) \in J_1\times\cdots\times J_N$, the
    interval
    \[ I_N(a_1,\dots,a_N) \coloneq \bigl[S(a_1,\dots,a_N,\gamma_{N+1},
        \gamma_{N+2},\dots),\, S(a_1,\dots,a_N,\beta_{N+1},\beta_{N+2},\dots)\bigr] \]
    equals $\bigcup_{a_{N+1} \in J_{N+1}} I_{N+1}(a_1,\dots,a_{N+1})$. Granting
    this claim, iterated use shows $\mathcal{S}$ equals the finite union
    $\bigcup_{(a_1,\dots,a_M) \in J_1 \times \cdots \times J_M} I_M(a_1,\dots,a_M)$
    of closed bounded intervals whose lengths (by hypothesis (1)) shrink to
    zero along refinement; so every point of the outer interval corresponds
    to a compatible sequence, proving the lemma.
    To prove the claim, it suffices to show that, for sufficiently large $N$,
    any $a_{N+1} \in J_{N+1}$ with $a_{N+1} \neq \gamma_{N+1}$ satisfies
    \[ S(\ldots,a_{N+1},\gamma_{N+2},\dots) \leq
      S(\ldots,a_{N+1}+1,\beta_{N+2},\dots), \]
    so consecutive intervals overlap. This reduces (after canceling shared
    terms of the two series whose comparison is immediate by (1)) to a
    two-term inequality involving indices $n = N-d+2$ and $n = N-d+3$. That
    inequality is equivalent to
    \[ \Bigl(\tfrac{a_{N-d+2}}{a_{N-d+3}}\Bigr)^{w_0}\cdots
       \Bigl(\tfrac{a_{N}}{a_{N+1}}\Bigr)^{w_{d-2}}
       \Bigl(\tfrac{a_{N+1}}{\beta_{N+2}}\Bigr)^{w_{d-1}} a_{N+1}
       \geq \frac{a_{N+1}\bigl(1 - \bigl(\tfrac{a_{N+1}}{a_{N+1}+1}
        \bigr)^{w_{d-1}}\bigr)}{\bigl(\tfrac{a_{N+1}}{a_{N+1}+1}\bigr)^{w_{d-2}}
        - \bigl(\tfrac{\beta_{N+2}}{\gamma_{N+2}}\bigr)^{w_{d-1}}}. \]
    As $N\to \infty$, the right-hand side is bounded above (using
    hypothesis (2) and $\lim_{x\to\infty} x(1 - (x/(x+1))^{w_{d-1}}) = w_{d-1}$)
    by a constant depending only on $\mathbf{w}$, while the left-hand side is
    at least $\bigl(\tfrac{\beta_{N-d+2}}{\gamma_{N-d+3}}\bigr)^{w_0}\cdots
    \bigl(\tfrac{\beta_{N+1}}{\beta_{N+2}}\bigr)^{w_{d-1}}\beta_{N+1}$, which
    tends to $\infty$ by hypothesis (3). Therefore the two-term inequality
    holds for all large $N$, completing the proof. -/)
  (title := /-- Non-constructive interval lemma. -/)
  (latexEnv := "lemma")]
lemma interval_union_rational (d : ℕ) (w : Fin d → ℕ)
    (hd : 1 ≤ d) (hw : 1 ≤ w ⟨d - 1, by omega⟩)
    (β γ : ℕ → ℕ)
    (hβ_pos : ∀ n, 0 < β n) (hβ_mono : Monotone β)
    (hγ_pos : ∀ n, 0 < γ n) (hγ_mono : Monotone γ)
    (hβγ : ∀ n, β n ≤ γ n)
    (hsum : Summable (fun n : ℕ =>
      (1 : ℝ) / ∏ j : Fin d, (β (n + 1 + j) : ℝ) ^ (w j : ℕ)))
    (hratio : Filter.Tendsto (fun n : ℕ => (β n : ℝ) / (γ n : ℝ))
      Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (fun n : ℕ =>
        (∏ j : Fin d,
          (if (j : ℕ) < d - 1
            then ((β (n + 1 + j) : ℝ) / (γ (n + 1 + j + 1) : ℝ)) ^ (w j : ℕ)
            else ((β (n + 1 + j) : ℝ) / (β (n + 1 + j + 1) : ℝ)) ^ (w j : ℕ))) *
          (β (n + d) : ℝ))
      Filter.atTop Filter.atTop) :
    ∃ a : ℕ → ℕ, (∀ n, β n ≤ a n ∧ a n ≤ γ n) ∧
      ∃ q : ℚ,
        (∑' n : ℕ, (1 : ℝ) / ∏ j : Fin d, (a (n + 1 + j) : ℝ) ^ (w j : ℕ)) =
          (q : ℝ) := by
  sorry

/-- Counterexample theorem: for every $C \in (1,\infty)$ a $\psi$-growth
sequence yielding a rational sum exists. -/
@[blueprint "thm:sharp-rational-example"
  (statement := /-- Fix a positive integer $d$ and let $\psi = \psi_d$ be the
    root of \cref{def:psi-root}. For every real $C \in (1,\infty)$ there
    exists a strictly increasing sequence of positive integers
    $\{a_n\}_{n=0}^\infty$ such that
    \[ a_n^{1/\psi^n} \to C \quad \text{as } n \to \infty \]
    and such that the real number
    $\sum_{n=1}^\infty 1/(a_n a_{n+1} \cdots a_{n+d-1})$ is rational. -/)
  (proof := /-- Set $c \coloneq \psi_d$; by \cref{lem:psi-root-equation},
    $c > 1$ and $c^d = c^{d-1} + 1$.
    Choose the auxiliary sequences $\beta_n \coloneq \lfloor C^{c^n + n^2 + 1}
    \rfloor$ and $\gamma_n \coloneq \lfloor C^{c^n + n^2 + n}\rfloor$, with
    the convention that indices $n \geq 1$ are the active ones (the values at
    $n = 0$ play no role in hypotheses or conclusion and may be fixed to be
    $1$). Both are monotonically non-decreasing sequences of positive integers
    with $\beta_n \leq \gamma_n$ for every $n \geq 1$.
    We verify the three hypotheses of \cref{lem:interval-union-rational} with
    $\mathbf{w} = (1,1,\dots,1)$. (1) Because $c > 1$, the product
    $\prod_{j=0}^{d-1} \beta_{n+j} = \prod_{j=0}^{d-1}
    \lfloor C^{c^{n+j}+\cdots}\rfloor$ grows double-exponentially in $n$, so
    its reciprocal is summable. (2) $\beta_n / \gamma_n = C^{-n+1}(1+o(1))
    \to 0$ as $n \to \infty$. (3) Substituting the explicit formulas and using
    $c^d = c^{d-1}+1$ from \cref{lem:psi-root-equation},
    \[ \Bigl(\prod_{j=0}^{d-2} \frac{\beta_{n+j}}{\gamma_{n+j+1}}\Bigr)
       \cdot \frac{\beta_{n+d-1}}{\beta_{n+d}} \cdot \beta_{n+d-1}
       = C^{\,\sum_{j=0}^{d-1}(c^{n+j} - c^{n+j+1}) + c^{n+d-1} + n^2 + O(n)}
       = C^{n^2 + O(n)} \to \infty. \]
    By \cref{lem:interval-union-rational}, there exists $\{a_n\}_{n=0}^\infty$
    of positive integers with $\beta_n \leq a_n \leq \gamma_n$ for every $n$
    and $S(\{a_n\}) \coloneq \sum_{n=1}^\infty 1/\prod_{j=0}^{d-1} a_{n+j}
    \in \mathbb{Q}$.
    From $\beta_n \leq a_n \leq \gamma_n$ and the explicit formulas,
    $\log a_n = c^n \log C + n^2 \log C + O(n) = c^n \log C (1 + o(1))$, hence
    $a_n^{1/c^n} \to C$, which is the required growth condition.
    Finally, $\{a_n\}$ becomes strictly increasing from some index onward
    (since $\gamma_n < \beta_{n+1}$ for all $n \geq n_0$ for some $n_0$, as
    $C^{c^{n+1}+\ldots}/C^{c^n + n^2 + n}\to\infty$); modifying the initial
    finite block of $\{a_n\}$ by setting $a_n \coloneq n$ for $n \leq n_0$
    preserves rationality of $S(\{a_n\})$ (rationality is invariant under
    finite modifications because each omitted term is rational), gives a
    strictly increasing sequence, and does not affect the $\psi$-growth limit
    (finitely many terms do not influence it). -/)
  (title := /-- Theorem~\ref{thm:erdos1051-sharp}, part (2) of the source. -/)
  (latexEnv := "theorem")]
theorem sharp_rational_example (d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 1 < C) :
    ∃ a : ℕ → ℕ, (∀ n, 0 < a n) ∧ StrictMono a ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / (psi_root d) ^ n))
        Filter.atTop (nhds C) ∧
      (∃ q : ℚ,
        (∑' n : ℕ, (1 : ℝ) / ∏ j : Fin d, (a (n + 1 + j) : ℝ)) = (q : ℝ)) := by
  sorry_using [interval_union_rational, psi_root_equation]
