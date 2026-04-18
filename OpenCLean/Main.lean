import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 0

/-! ### Polynomial-root foundations ($P_{\mathbf{w}}$, $\widetilde{P}_{\mathbf{w}}$, $c_{\mathbf{w}}$, $\tilde{c}_{\mathbf{w}}$, $\psi_d$) -/

@[blueprint "def:max-weight-W"
  (statement := /-- Fix a positive integer $d \in \mathbb{N}$ and a sequence of non-negative
    integers $w : \mathbb{N} \to \mathbb{N}$, interpreted as the weight tuple
    $(w_0, w_1, \dots, w_{d-1})$. Define
    \[ W := \max\{w_0, w_1, \dots, w_{d-1}\}. \]
    By convention, when $d = 0$ the empty supremum is taken to be $0$. -/)
  (title := /-- The Maximum Weight $W$ -/)
  (latexEnv := "definition")]
def max_weight_W (d : ℕ) (w : ℕ → ℕ) : ℕ :=
  Finset.sup (Finset.range d) w

@[blueprint "def:poly-P-w"
  (statement := /-- Fix $d \in \mathbb{N}$ and $w : \mathbb{N} \to \mathbb{N}$. The polynomial
    $P_{\mathbf{w}} : \mathbb{R} \to \mathbb{R}$ is defined by
    \[ P_{\mathbf{w}}(x) := (x - 1) \sum_{j=0}^{d-1} w_j \, x^{j} \;-\; W \, x^{d-1}, \]
    where $W = \max\{w_0, \dots, w_{d-1}\}$ as in \cref{def:max-weight-W}. -/)
  (title := /-- The Polynomial $P_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def poly_P_w (d : ℕ) (w : ℕ → ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * x ^ j) - (max_weight_W d w : ℝ) * x ^ (d - 1)

@[blueprint "def:poly-tilde-P-w"
  (statement := /-- Fix $d \in \mathbb{N}$ and $w : \mathbb{N} \to \mathbb{N}$. The polynomial
    $\widetilde{P}_{\mathbf{w}} : \mathbb{R} \to \mathbb{R}$ is defined by
    \[ \widetilde{P}_{\mathbf{w}}(x) := (x - 1) \sum_{j=0}^{d-1} w_j \, x^{j} \;-\; x^{d-1}. \] -/)
  (title := /-- The Polynomial $\widetilde{P}_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def poly_tilde_P_w (d : ℕ) (w : ℕ → ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * x ^ j) - x ^ (d - 1)

@[blueprint "def:c-w"
  (statement := /-- Fix $d \in \mathbb{N}$ and $w : \mathbb{N} \to \mathbb{N}$. Define
    $c_{\mathbf{w}} \in \mathbb{R}$ via Hilbert's $\varepsilon$-operator as some real number
    $x$ satisfying $1 < x$ and $P_{\mathbf{w}}(x) = 0$, when such an $x$ exists; otherwise an
    arbitrary real. Under the standing hypotheses $d \ge 1$ and $w_{d-1} \ge 1$,
    \cref{lem:P-w-positive-root-exists-unique} guarantees that $c_{\mathbf{w}}$ is the unique
    positive real root of $P_{\mathbf{w}}$, and that $c_{\mathbf{w}} > 1$. -/)
  (title := /-- The Constant $c_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def c_w (d : ℕ) (w : ℕ → ℕ) : ℝ :=
  Classical.epsilon (fun x : ℝ => 1 < x ∧ poly_P_w d w x = 0)

@[blueprint "def:tilde-c-w"
  (statement := /-- Fix $d \in \mathbb{N}$ and $w : \mathbb{N} \to \mathbb{N}$. Define
    $\tilde{c}_{\mathbf{w}} \in \mathbb{R}$ via Hilbert's $\varepsilon$-operator as some real
    number $x$ that is a root of $\widetilde{P}_{\mathbf{w}}$, satisfies $x > 1$, and is at
    least every positive real root of $\widetilde{P}_{\mathbf{w}}$; otherwise an arbitrary
    real. Under the standing hypotheses $d \ge 1$ and $w_{d-1} \ge 1$,
    \cref{lem:tilde-P-w-largest-positive-root} guarantees that $\tilde{c}_{\mathbf{w}}$ is the
    largest positive real root of $\widetilde{P}_{\mathbf{w}}$, and that
    $\tilde{c}_{\mathbf{w}} > 1$. -/)
  (title := /-- The Constant $\tilde{c}_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def tilde_c_w (d : ℕ) (w : ℕ → ℕ) : ℝ :=
  Classical.epsilon (fun x : ℝ =>
    1 < x ∧ poly_tilde_P_w d w x = 0 ∧
      ∀ y : ℝ, 0 < y → poly_tilde_P_w d w y = 0 → y ≤ x)

@[blueprint "def:psi-d"
  (statement := /-- Fix $d \in \mathbb{N}$. Define $\psi_d \in \mathbb{R}$ via Hilbert's
    $\varepsilon$-operator as some real number $x$ satisfying $1 < x$ and
    $x^{d} = x^{d-1} + 1$, when such an $x$ exists; otherwise an arbitrary real. For $d \ge 1$,
    \cref{lem:psi-d-eq-c-w-of-ones} identifies $\psi_d$ with $c_{\mathbf{w}}$ for the all-ones
    weight tuple, hence with the unique positive solution of $\psi^d = \psi^{d-1} + 1$ that is
    greater than $1$. -/)
  (title := /-- The Constant $\psi_d$ -/)
  (latexEnv := "definition")]
noncomputable def psi_d (d : ℕ) : ℝ :=
  Classical.epsilon (fun x : ℝ => 1 < x ∧ x ^ d = x ^ (d - 1) + 1)

/-! ### Series and auxiliary sequences ($x_n$, $S_{\mathbf{w}}$, $\mu_n$, $D_N$, $r_N$) -/

@[blueprint "def:weighted-product-x"
  (statement := /-- Fix $d \in \mathbb{N}$, a weight tuple $w : \mathbb{N} \to \mathbb{N}$, and
    a sequence $a : \mathbb{N} \to \mathbb{N}$ of natural numbers. For every $n \in \mathbb{N}$,
    define the weighted product
    \[ x_{n} := \prod_{j=0}^{d-1} a(n+j)^{\,w_j} \in \mathbb{R}, \]
    interpreted with the convention that the empty product (when $d = 0$) is $1$. -/)
  (title := /-- The Weighted Product $x_n$ -/)
  (latexEnv := "definition")]
noncomputable def weighted_product_x
    (d : ℕ) (w : ℕ → ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ (w j)

@[blueprint "def:S-w-series"
  (statement := /-- Fix $d \in \mathbb{N}$, $w : \mathbb{N} \to \mathbb{N}$, and sequences
    $a, b : \mathbb{N} \to \mathbb{N}$. Define the formal series
    \[ S_{\mathbf{w}}(\{a_n\},\{b_n\}) := \sum_{n=0}^{\infty} \frac{b(n)}{x_{n}}, \]
    where $x_n = \prod_{j=0}^{d-1} a(n+j)^{w_j}$ as in \cref{def:weighted-product-x}. The sum
    is taken using \texttt{tsum}; if the series fails to converge, the value is $0$ by
    convention. -/)
  (title := /-- The Series $S_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def S_w_series
    (d : ℕ) (w : ℕ → ℕ) (a b : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (b n : ℝ) / weighted_product_x d w a n

@[blueprint "def:mu-seq"
  (statement := /-- Fix a sequence $a : \mathbb{N} \to \mathbb{N}$ and a real $c \in \mathbb{R}$.
    Define
    \[ \mu_n := \frac{\log a(n)}{c^{\,n}} \in \mathbb{R} \]
    for every $n \in \mathbb{N}$, with $\log$ denoting the natural logarithm. -/)
  (title := /-- The Sequence $\mu_n = \log a_n / c^n$ -/)
  (latexEnv := "definition")]
noncomputable def mu_seq (a : ℕ → ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  Real.log (a n) / c ^ n

@[blueprint "def:D-N-seq"
  (statement := /-- Fix $d \in \mathbb{N}$, $w : \mathbb{N} \to \mathbb{N}$, and a sequence
    $a : \mathbb{N} \to \mathbb{N}$. Define
    \[ D_N := \prod_{k=0}^{N+d-2} a(k)^{W} \in \mathbb{N}, \]
    where $W = \max\{w_0, \dots, w_{d-1}\}$ as in \cref{def:max-weight-W}. The integer $N+d-1$
    is interpreted via natural-number subtraction. -/)
  (title := /-- The Common Denominator $D_N$ -/)
  (latexEnv := "definition")]
def D_N_seq (d : ℕ) (w : ℕ → ℕ) (a : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (N + d - 1), (a k) ^ (max_weight_W d w)

@[blueprint "def:tail-r-N"
  (statement := /-- Fix $d \in \mathbb{N}$, $w : \mathbb{N} \to \mathbb{N}$, and sequences
    $a, b : \mathbb{N} \to \mathbb{N}$. Define the tail
    \[ r_N := \sum_{n=N}^{\infty} \frac{b(n)}{x_{n}} = \sum_{m=0}^{\infty} \frac{b(N+m)}{x_{N+m}}, \]
    using $x_n$ from \cref{def:weighted-product-x}. -/)
  (title := /-- The Tail $r_N$ -/)
  (latexEnv := "definition")]
noncomputable def tail_r_N
    (d : ℕ) (w : ℕ → ℕ) (a b : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑' m : ℕ, (b (N + m) : ℝ) / weighted_product_x d w a (N + m)

/-! ### Standing analytic hypotheses (bundled as a structure) -/

@[blueprint "def:erdos-graham-hypotheses"
  (statement := /-- Bundle of the standing hypotheses of \cref{thm:erdos1051-gen}. Fix
    $d \in \mathbb{N}$, a weight tuple $w : \mathbb{N} \to \mathbb{N}$, sequences
    $a, b : \mathbb{N} \to \mathbb{N}$, and reals $\eta, \tau \in \mathbb{R}$. The bundle
    \texttt{erdos_graham_hypotheses} packages:
    \begin{itemize}
    \item $d \ge 1$ and $w_{d-1} \ge 1$;
    \item $a(n) > 0$ and $b(n) > 0$ for every $n \in \mathbb{N}$;
    \item $a$ is monotonically (i.e., non-strictly) increasing;
    \item the polynomial bound $b(n) \le n^{\eta}$ for all sufficiently large $n$;
    \item the lower bound $x_n \ge n^{1+\tau}$ for all sufficiently large $n$, where
      $x_n$ is from \cref{def:weighted-product-x};
    \item the rate ordering $0 < \eta < \tau$;
    \item the limsup condition $\limsup_{n \to \infty} \mu_n = +\infty$, where
      $\mu_n = \log a(n) / c_{\mathbf{w}}^{\,n}$ as in \cref{def:mu-seq} with
      $c = c_{\mathbf{w}}$ from \cref{def:c-w}.
    \end{itemize} -/)
  (title := /-- The Standing Hypotheses of Theorem~\ref{thm:erdos1051-gen} -/)
  (latexEnv := "definition")]
structure erdos_graham_hypotheses
    (d : ℕ) (w : ℕ → ℕ) (a b : ℕ → ℕ) (η τ : ℝ) : Prop where
  hd : 0 < d
  hw : 0 < w (d - 1)
  ha_pos : ∀ n, 0 < a n
  hb_pos : ∀ n, 0 < b n
  ha_mono : Monotone a
  hb_bound : ∀ᶠ n : ℕ in Filter.atTop, (b n : ℝ) ≤ (n : ℝ) ^ η
  hx_bound : ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ (1 + τ) ≤ weighted_product_x d w a n
  hη_pos : 0 < η
  hητ : η < τ
  hμ_limsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M < mu_seq a (c_w d w) n

/-! ### Foundational lemmas about the polynomial roots -/

@[blueprint "lem:P-w-positive-root-exists-unique"
  (statement := /-- Fix $d \ge 1$ and a tuple of non-negative integers
    $(w_0, w_1, \dots, w_{d-1})$ with $w_{d-1} \ge 1$, encoded as a function
    $w : \mathbb{N} \to \mathbb{N}$. The polynomial $P_{\mathbf{w}}$ defined in
    \cref{def:poly-P-w} has exactly one real root in $(1, \infty)$, and no real root in
    $(0, 1]$. -/)
  (proof := /-- Use the factorization
    \[ P_{\mathbf{w}}(x) = (x - 1) Q(x) - W, \qquad
       Q(x) := w_{d-1} x^{d-1} - \sum_{j=0}^{d-2} (W - w_j)\, x^{j}. \]
    On $(0, 1]$ we have $(x - 1) \le 0$ and $\sum w_j x^{j} \ge 0$, so the first summand of
    $P_{\mathbf{w}}(x)$ is non-positive, while $-W x^{d-1} \le -w_{d-1} \le -1 < 0$ at $x = 1$
    and $-W x^{d-1} \le 0$ for $x \in (0, 1)$; hence $P_{\mathbf{w}}(x) < 0$ on $(0, 1]$, so
    $P_{\mathbf{w}}$ has no positive root in $(0, 1]$.
    For $x > 1$, the function $(x - 1) Q(x)$ is monotonically increasing on a sufficiently
    large interval. Indeed, applying Descartes' rule of signs to $Q$, whose coefficient
    sequence reads
    \[ -(W - w_0),\ -(W - w_1),\ \dots,\ -(W - w_{d-2}),\ w_{d-1}, \]
    we find at most one sign change, hence $Q$ has at most one positive real root. Combined
    with $Q(0) = -(W - w_0) \le 0$ and $Q(x) \to +\infty$ as $x \to \infty$ (since the leading
    coefficient $w_{d-1}$ is positive), $Q$ has exactly one positive root, and is strictly
    negative below it and strictly positive above it. Consequently $(x-1) Q(x) - W$ is
    eventually strictly increasing on $(1, \infty)$ and crosses $0$ at exactly one point,
    which is the unique positive real root of $P_{\mathbf{w}}$, and lies in $(1, \infty)$. -/)
  (title := /-- Existence and Uniqueness of the Positive Root of $P_{\mathbf{w}}$ -/)
  (latexEnv := "lemma")]
lemma P_w_positive_root_exists_unique (d : ℕ) (w : ℕ → ℕ)
    (hd : 0 < d) (hw : 0 < w (d - 1)) :
    (∃! x : ℝ, 1 < x ∧ poly_P_w d w x = 0) ∧
      (∀ x : ℝ, 0 < x → x ≤ 1 → poly_P_w d w x ≠ 0) := by
  sorry

@[blueprint "lem:tilde-P-w-largest-positive-root"
  (statement := /-- Fix $d \ge 1$ and a tuple of non-negative integers
    $(w_0, \dots, w_{d-1})$ with $w_{d-1} \ge 1$. The polynomial $\widetilde{P}_{\mathbf{w}}$
    defined in \cref{def:poly-tilde-P-w} has at least one positive real root, and among them
    there is a largest one, which lies in $(1, \infty)$. -/)
  (proof := /-- The polynomial $\widetilde{P}_{\mathbf{w}}$ has finitely many real roots
    because it is a polynomial of degree at most $d$ with positive leading coefficient
    $w_{d-1} \ge 1$. Indeed,
    \[ \widetilde{P}_{\mathbf{w}}(x) = w_{d-1}\, x^{d} + (\text{lower-degree terms}) \]
    so $\widetilde{P}_{\mathbf{w}}(x) \to +\infty$ as $x \to +\infty$. At $x = 1$,
    \[ \widetilde{P}_{\mathbf{w}}(1) = (1-1) \sum_{j} w_j - 1^{d-1} = -1 < 0. \]
    By the intermediate value theorem applied on $[1, M]$ for sufficiently large $M$,
    $\widetilde{P}_{\mathbf{w}}$ has at least one real root in $(1, \infty)$. The set of
    positive real roots is finite (at most $d$ elements), hence has a maximum, which lies in
    $(1, \infty)$. -/)
  (title := /-- Existence of the Largest Positive Root of $\widetilde{P}_{\mathbf{w}}$ -/)
  (latexEnv := "lemma")]
lemma tilde_P_w_largest_positive_root (d : ℕ) (w : ℕ → ℕ)
    (hd : 0 < d) (hw : 0 < w (d - 1)) :
    ∃ x : ℝ, 1 < x ∧ poly_tilde_P_w d w x = 0 ∧
      ∀ y : ℝ, 0 < y → poly_tilde_P_w d w y = 0 → y ≤ x := by
  sorry

@[blueprint "lem:c-w-gt-one-and-root"
  (statement := /-- Fix $d \ge 1$ and $w : \mathbb{N} \to \mathbb{N}$ with $w_{d-1} \ge 1$.
    The constant $c_{\mathbf{w}}$ defined in \cref{def:c-w} satisfies $1 < c_{\mathbf{w}}$
    and $P_{\mathbf{w}}(c_{\mathbf{w}}) = 0$. -/)
  (proof := /-- By \cref{lem:P-w-positive-root-exists-unique}, the predicate
    $1 < x \wedge P_{\mathbf{w}}(x) = 0$ is satisfiable. Hilbert's $\varepsilon$-operator
    therefore selects some real number $c_{\mathbf{w}}$ for which the predicate holds; this
    is the content of the definition of $c_{\mathbf{w}}$ in \cref{def:c-w}. -/)
  (title := /-- The Constant $c_{\mathbf{w}}$ is a Positive Root of $P_{\mathbf{w}}$ -/)
  (latexEnv := "lemma")]
lemma c_w_gt_one_and_root (d : ℕ) (w : ℕ → ℕ)
    (hd : 0 < d) (hw : 0 < w (d - 1)) :
    1 < c_w d w ∧ poly_P_w d w (c_w d w) = 0 := by
  sorry_using [P_w_positive_root_exists_unique]

@[blueprint "lem:tilde-c-w-gt-one-and-root"
  (statement := /-- Fix $d \ge 1$ and $w : \mathbb{N} \to \mathbb{N}$ with $w_{d-1} \ge 1$.
    The constant $\tilde{c}_{\mathbf{w}}$ defined in \cref{def:tilde-c-w} satisfies
    $1 < \tilde{c}_{\mathbf{w}}$ and $\widetilde{P}_{\mathbf{w}}(\tilde{c}_{\mathbf{w}}) = 0$,
    and is at least every positive real root of $\widetilde{P}_{\mathbf{w}}$. -/)
  (proof := /-- By \cref{lem:tilde-P-w-largest-positive-root}, the predicate stating that $x$
    is a root of $\widetilde{P}_{\mathbf{w}}$ greater than $1$ and at least every positive real
    root is satisfiable. Hilbert's $\varepsilon$-operator therefore selects some real number
    $\tilde{c}_{\mathbf{w}}$ for which the predicate holds; this is the content of the
    definition of $\tilde{c}_{\mathbf{w}}$ in \cref{def:tilde-c-w}. -/)
  (title := /-- The Constant $\tilde{c}_{\mathbf{w}}$ is the Largest Positive Root of
    $\widetilde{P}_{\mathbf{w}}$ -/)
  (latexEnv := "lemma")]
lemma tilde_c_w_gt_one_and_root (d : ℕ) (w : ℕ → ℕ)
    (hd : 0 < d) (hw : 0 < w (d - 1)) :
    1 < tilde_c_w d w ∧ poly_tilde_P_w d w (tilde_c_w d w) = 0 ∧
      (∀ y : ℝ, 0 < y → poly_tilde_P_w d w y = 0 → y ≤ tilde_c_w d w) := by
  sorry_using [tilde_P_w_largest_positive_root]

@[blueprint "lem:psi-d-eq-c-w-of-ones"
  (statement := /-- Fix $d \ge 1$. The constant $\psi_d$ from \cref{def:psi-d} equals
    $c_{\mathbf{w}}$ from \cref{def:c-w} when applied to the all-ones weight tuple
    $w \equiv 1$. Equivalently, $\psi_d$ is the unique real number greater than $1$ satisfying
    $\psi_d^{\,d} = \psi_d^{\,d-1} + 1$. -/)
  (proof := /-- For the all-ones weight tuple $w_j \equiv 1$, the maximum weight is $W = 1$
    and the polynomial $P_{\mathbf{w}}$ from \cref{def:poly-P-w} simplifies as follows. Using
    the geometric-series identity $(x-1) \sum_{j=0}^{d-1} x^{j} = x^{d} - 1$, we obtain
    \[ P_{\mathbf{w}}(x) \;=\; (x^{d} - 1) - x^{d-1} \;=\; x^{d} - x^{d-1} - 1. \]
    Hence the equation $P_{\mathbf{w}}(x) = 0$ is equivalent to $x^{d} = x^{d-1} + 1$.
    Combined with the requirement $x > 1$, the predicate defining $\psi_d$ in
    \cref{def:psi-d} coincides with the predicate defining $c_{\mathbf{w}}$ in
    \cref{def:c-w} for the all-ones $w$. By
    \cref{lem:P-w-positive-root-exists-unique}, this predicate has a unique satisfier in
    $(1, \infty)$, so Hilbert's $\varepsilon$-operator selects the same value for both
    definitions. -/)
  (title := /-- $\psi_d$ Coincides with $c_{\mathbf{w}}$ for the All-Ones Weight Tuple -/)
  (latexEnv := "lemma")]
lemma psi_d_eq_c_w_of_ones (d : ℕ) (hd : 0 < d) :
    psi_d d = c_w d (fun _ => 1) ∧ 1 < psi_d d ∧
      psi_d d ^ d = psi_d d ^ (d - 1) + 1 := by
  sorry_using [P_w_positive_root_exists_unique]

/-! ### Tool lemmas (Mahler, Borel, dyadic, local-peak) -/

@[blueprint "lem:mahler-irrationality-criterion"
  (statement := /-- Let $\{z_n\}_{n=0}^{\infty}$ be a sequence of non-negative rationals with
    $z_n > 0$ for infinitely many $n$, and assume that the series $\sum_{n=0}^{\infty} z_n$
    converges with sum $S \in \mathbb{R}$. Let $\{D_N\}_{N=0}^{\infty}$ be a sequence of
    positive integers such that $D_N \cdot \sum_{n=0}^{N-1} z_n$ is an integer for every
    $N \in \mathbb{N}$. If
    \[ \liminf_{N \to \infty} D_N \Bigl(S - \sum_{n=0}^{N-1} z_n\Bigr) \;=\; 0, \]
    then $S$ is irrational. -/)
  (proof := /-- We argue by contradiction: assume $S$ is rational and write $S = p/q$ in
    lowest terms, with $q$ a positive integer. For every $N \in \mathbb{N}$, the difference
    \[ D_N \Bigl(S - \sum_{n=0}^{N-1} z_n\Bigr) \;=\; D_N \cdot S \;-\; D_N \cdot \sum_{n=0}^{N-1} z_n \]
    is a rational number whose denominator divides $q$, since $D_N \cdot S = D_N \cdot p / q$
    has denominator dividing $q$ and $D_N \cdot \sum_{n=0}^{N-1} z_n$ is by hypothesis an
    integer. The difference is non-negative because $z_n \ge 0$ for every $n$, and is
    strictly positive because $z_n > 0$ for infinitely many $n$ (so the tail is strictly
    positive at every stage). Hence the difference is at least $1/q > 0$ for every $N$, which
    contradicts the assumption that its liminf equals $0$. -/)
  (title := /-- Mahler's Irrationality Criterion -/)
  (latexEnv := "lemma")]
lemma mahler_irrationality_criterion
    (z : ℕ → ℚ) (hz_nonneg : ∀ n, 0 ≤ z n)
    (hz_inf : Set.Infinite {n : ℕ | 0 < z n})
    (S : ℝ) (hS : HasSum (fun n => (z n : ℝ)) S)
    (D : ℕ → ℕ) (hD_pos : ∀ N, 0 < D N)
    (hDz_int : ∀ N, ∃ k : ℤ,
      (D N : ℝ) * (∑ n ∈ Finset.range N, (z n : ℝ)) = (k : ℝ))
    (hliminf : Filter.liminf
      (fun N : ℕ =>
        (D N : ℝ) * (S - ∑ n ∈ Finset.range N, (z n : ℝ)))
      Filter.atTop = 0) :
    Irrational S := by
  sorry

@[blueprint "lem:borel-peak-set-infinite"
  (statement := /-- Let $\{\delta_n\}_{n=0}^{\infty}$ and $\{\mu_n\}_{n=0}^{\infty}$ be
    sequences of strictly positive real numbers with $\sum_{n=0}^{\infty} \delta_n < \infty$
    and $\limsup_{n \to \infty} \mu_n = +\infty$. The peak-index set
    \[ \mathcal{P} \;:=\; \bigl\{\, m \in \mathbb{N} \,:\, \mu_{m+1} > (1 + \delta_{m})\,
       \max_{0 \le k \le m} \mu_{k} \,\bigr\} \]
    is infinite. -/)
  (proof := /-- Suppose, for contradiction, that $\mathcal{P}$ is finite, and let $n_0$ be its
    largest element (or $n_0 := -1$ if $\mathcal{P}$ is empty). Then for every integer
    $n \ge n_0 + 1$, the index $n$ does not belong to $\mathcal{P}$, so
    $\mu_{n+1} \le (1 + \delta_n)\, \max_{0 \le k \le n} \mu_k$. Iterating from $n_0 + 1$
    upwards yields, for every $n \ge n_0 + 1$,
    \[ \mu_{n+1} \;\le\; \mu_{n_0+1}\, \prod_{k=n_0+1}^{n} (1 + \delta_{k})
       \;\le\; \mu_{n_0+1}\, \prod_{k=0}^{\infty} (1 + \delta_{k}). \]
    Since $\prod_{k=0}^{\infty} (1 + \delta_k) \le \exp\!\bigl(\sum_{k=0}^{\infty} \delta_k\bigr)
    < \infty$ by the convergence of $\sum \delta_n$, the right-hand side is a finite
    constant. Therefore $\{\mu_n\}_{n=0}^{\infty}$ is bounded above, contradicting the
    assumption $\limsup \mu_n = +\infty$. -/)
  (title := /-- Borel--Erd\H{o}s Trick: Infinitely Many Peak Indices -/)
  (latexEnv := "lemma")]
lemma borel_peak_set_infinite
    (δ μ : ℕ → ℝ) (hδ_pos : ∀ n, 0 < δ n) (hμ_pos : ∀ n, 0 < μ n)
    (hδ_sum : Summable δ)
    (hμ_limsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M < μ n) :
    Set.Infinite
      {m : ℕ | ∀ k ≤ m, (1 + δ m) * μ k < μ (m + 1)} := by
  sorry

@[blueprint "lem:dyadic-poly-bound"
  (statement := /-- Let $e \le x_Q \le x_{Q+1} \le \cdots \le x_R$ be a non-decreasing finite
    sequence of real numbers indexed on integers $Q \le k \le R$, and let $0 \le y_k \le k^{\eta}$
    for some $\eta \ge 0$ and every such $k$. If there exists $\tau > \eta$ with
    $x_k \ge k^{1+\tau}$ for every $k \in [Q, R] \cap \mathbb{N}$, then
    \[ \sum_{k=Q}^{R} \frac{y_k}{x_k} \;\ll_{\eta, \tau}\;
       \frac{1}{x_{Q}^{\,(\tau - \eta)/(1 + \tau)}}, \]
    where the implicit constant depends only on $\eta$ and $\tau$. -/)
  (proof := /-- Decompose the index range $[Q, R] \cap \mathbb{N}$ into dyadic blocks. For
    every integer $j \ge 0$ set
    \[ I(j) \;:=\; \{\, k \in [Q, R] \cap \mathbb{N} \,:\, 2^{j} x_Q \le x_k \le 2^{j+1} x_Q\, \}. \]
    Then
    \[ \sum_{k=Q}^{R} \frac{y_k}{x_k}
       \;\le\; \sum_{j=0}^{\infty} \frac{\sum_{k \in I(j)} y_k}{2^{j} x_Q}. \]
    For $k \in I(j)$, the bound $x_k \ge k^{1+\tau}$ together with
    $x_k \le 2^{j+1} x_Q$ gives
    $k \le (2^{j+1} x_Q)^{1/(1+\tau)}$, hence the cardinality satisfies
    $\#I(j) \le \max I(j) \le (2^{j+1} x_Q)^{1/(1+\tau)}$. The bound $y_k \le k^{\eta}$ then
    gives $y_k \le (2^{j+1} x_Q)^{\eta/(1+\tau)}$, so
    \[ \sum_{k \in I(j)} y_k \;\le\; (2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}. \]
    Substituting yields
    \[ \sum_{k=Q}^{R} \frac{y_k}{x_k} \;\le\;
       \sum_{j=0}^{\infty} \frac{(2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}}{2^{j} x_Q}
       \;\ll\; \frac{1}{x_Q^{(\tau-\eta)/(1+\tau)}}\,
       \sum_{j=0}^{\infty} \Bigl(\frac{1}{2^{(\tau-\eta)/(1+\tau)}}\Bigr)^{j}. \]
    The geometric series converges because $\tau > \eta$, completing the proof. -/)
  (title := /-- Dyadic Polynomial-Tail Bound -/)
  (latexEnv := "lemma")]
lemma dyadic_poly_bound
    (η τ : ℝ) (hη : 0 ≤ η) (hητ : η < τ)
    (x y : ℕ → ℝ) (hx_mono : Monotone x) (hx_e : Real.exp 1 ≤ x 0)
    (hy_nonneg : ∀ k, 0 ≤ y k)
    (Q R : ℕ) (hQR : Q ≤ R)
    (hy_bound : ∀ k, Q ≤ k → k ≤ R → y k ≤ (k : ℝ) ^ η)
    (hx_bound : ∀ k, Q ≤ k → k ≤ R → (k : ℝ) ^ (1 + τ) ≤ x k) :
    ∃ C : ℝ, 0 < C ∧
      (∑ k ∈ Finset.Icc Q R, y k / x k) ≤
        C / (x Q) ^ ((τ - η) / (1 + τ)) := by
  sorry

@[blueprint "lem:dyadic-exp-bound"
  (statement := /-- Let $e \le x_Q \le x_{Q+1} \le \cdots \le x_R$ be a non-decreasing finite
    sequence of real numbers, and let $0 \le y_k \le k^{\eta}$ for some $\eta \ge 0$. If
    $x_k \ge e^{k}$ for every $k \in [Q, R] \cap \mathbb{N}$, then
    \[ \sum_{k=Q}^{R} \frac{y_k}{x_k} \;\ll_{\eta}\;
       \frac{(\log x_Q)^{1+\eta}}{x_Q}, \]
    where the implicit constant depends only on $\eta$. -/)
  (proof := /-- Decompose the index range $[Q, R] \cap \mathbb{N}$ into dyadic blocks. For
    every integer $j \ge 0$ set
    \[ I(j) \;:=\; \{\, k \in [Q, R] \cap \mathbb{N} \,:\, 2^{j} x_Q \le x_k \le 2^{j+1} x_Q\,\}. \]
    Then
    \[ \sum_{k=Q}^{R} \frac{y_k}{x_k}
       \;\le\; \sum_{j=0}^{\infty} \frac{\sum_{k \in I(j)} y_k}{2^{j} x_Q}. \]
    For $k \in I(j)$, the bound $x_k \ge e^{k}$ together with $x_k \le 2^{j+1} x_Q$ gives
    $k \le \log(2^{j+1} x_Q) \ll j + \log x_Q$. Hence
    \[ y_k \;\le\; k^{\eta} \;\ll\; (j + \log x_Q)^{\eta}, \qquad
       \#I(j) \;\le\; \max I(j) \;\ll\; j + \log x_Q, \]
    so
    \[ \sum_{k \in I(j)} y_k \;\ll\; (j + \log x_Q)^{1 + \eta}. \]
    Substituting yields
    \[ \sum_{k=Q}^{R} \frac{y_k}{x_k} \;\ll\;
       \sum_{j=0}^{\infty} \frac{(j + \log x_Q)^{1+\eta}}{2^{j} x_Q}
       \;\ll\; \frac{(\log x_Q)^{1+\eta}}{x_Q}, \]
    where the last step uses the elementary bound $\sum_{j=0}^{\infty} (j + L)^{1+\eta} / 2^{j}
    \ll L^{1+\eta}$ for $L \ge 1$. -/)
  (title := /-- Dyadic Exponential-Tail Bound -/)
  (latexEnv := "lemma")]
lemma dyadic_exp_bound
    (η : ℝ) (hη : 0 ≤ η)
    (x y : ℕ → ℝ) (hx_mono : Monotone x) (hx_e : Real.exp 1 ≤ x 0)
    (hy_nonneg : ∀ k, 0 ≤ y k)
    (Q R : ℕ) (hQR : Q ≤ R) (hQ_pos : 0 < Q)
    (hy_bound : ∀ k, Q ≤ k → k ≤ R → y k ≤ (k : ℝ) ^ η)
    (hx_bound : ∀ k : ℕ, Q ≤ k → k ≤ R → Real.exp (k : ℝ) ≤ x k) :
    ∃ C : ℝ, 0 < C ∧
      (∑ k ∈ Finset.Icc Q R, y k / x k) ≤
        C * (Real.log (x Q)) ^ (1 + η) / x Q := by
  sorry

@[blueprint "lem:local-peak-bound"
  (statement := /-- Fix $d \ge 1$ and $w : \mathbb{N} \to \mathbb{N}$ with $w_{d-1} \ge 1$.
    Let $a : \mathbb{N} \to \mathbb{N}$ be a sequence of positive integers, and let $c =
    c_{\mathbf{w}}$ from \cref{def:c-w} with $\mu_n := \log a(n) / c^{n}$ as in
    \cref{def:mu-seq}. Suppose indices $P, L, m \in \mathbb{N}$ satisfy $L + d = m + 2$ and
    $P \le L$, and that
    \[ \mu_{m+1} \;>\; \Bigl(1 + \frac{1}{(m)^{2}}\Bigr) \, \max_{P \le k \le m} \mu_{k}. \]
    Then
    \[ \frac{(\,\prod_{k=P}^{m} a(k)\,)^{W}}{\,x_{L}\,}
       \;\le\; a(m+1)^{-1/(m^{2}+1)}, \]
    where $x_L = \prod_{j=0}^{d-1} a(L+j)^{w_j}$ from \cref{def:weighted-product-x} and
    $W = \max\{w_0, \dots, w_{d-1}\}$ from \cref{def:max-weight-W}. -/)
  (proof := /-- The choice $L = m - d + 2$ implies $L + d - 1 = m + 1$, so
    $x_{L} = a(L)^{w_0} \cdots a(L+d-1)^{w_{d-1}} = a(m-d+2)^{w_0} \cdots a(m+1)^{w_{d-1}}$.
    Take logarithms and use \cref{lem:c-w-gt-one-and-root}, which gives
    $W c^{d-1} = (c-1) \sum_{j=0}^{d-1} w_{j}\, c^{j}$ via $P_{\mathbf{w}}(c) = 0$. Hence
    \[ W \sum_{k=P}^{m} c^{k} \;\le\; \frac{W c^{m+1}}{c-1}
       \;=\; c^{m+2-d}\, \frac{W c^{d-1}}{c-1}
       \;=\; c^{L}\, \sum_{j=0}^{d-1} w_{j}\, c^{j}. \]
    Substituting,
    \begin{align*}
    \log \frac{(\prod_{k=P}^{m} a(k))^{W}}{x_{L}}
    &= W \sum_{k=P}^{m} c^{k}\, \mu_{k} - \sum_{j=0}^{d-1} w_{j}\, c^{L+j}\, \mu_{L+j} \\
    &= \sum_{k=P}^{L-1} W c^{k} \mu_{k} + \sum_{k=L}^{m} (W - w_{k-L})\, c^{k} \mu_{k}
       - w_{d-1}\, c^{m+1}\, \mu_{m+1} \\
    &\le \frac{\mu_{m+1}}{1 + 1/m^{2}}\,
       \Bigl(\, W \sum_{k=P}^{m} c^{k}\, -\, c^{L}\, \sum_{j=0}^{d-2} w_{j}\, c^{j}\, \Bigr)
       \;-\; w_{d-1}\, c^{m+1}\, \mu_{m+1} \\
    &\le \frac{\mu_{m+1}}{1 + 1/m^{2}}\, w_{d-1}\, c^{m+1}\,
       \;-\; w_{d-1}\, c^{m+1}\, \mu_{m+1} \\
    &= \frac{-\,(1/m^{2})\,\mu_{m+1}}{1 + 1/m^{2}}\, w_{d-1}\, c^{m+1}
       \;\le\; -\,\frac{c^{m+1}\, \mu_{m+1}}{m^{2} + 1},
    \end{align*}
    where the third line uses the assumed peak inequality and the fact that the sum of the
    bracketed terms is at most $w_{d-1}\, c^{m+1}$ by the algebraic identity above. The fourth
    line uses $w_{d-1} \ge 1$. Exponentiating,
    \[ \frac{(\,\prod_{k=P}^{m} a(k)\,)^{W}}{x_{L}}
       \;\le\; \exp\!\Bigl(-\, \frac{c^{m+1}\, \mu_{m+1}}{m^{2}+1}\Bigr)
       \;=\; \exp\!\Bigl(-\, \frac{\log a(m+1)}{m^{2}+1}\Bigr)
       \;=\; a(m+1)^{-1/(m^{2}+1)}, \]
    as claimed. -/)
  (title := /-- Local-Peak Inequality -/)
  (latexEnv := "lemma")]
lemma local_peak_bound
    (d : ℕ) (w : ℕ → ℕ) (hd : 0 < d) (hw : 0 < w (d - 1))
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n)
    (P L m : ℕ) (hLd : L + d = m + 2) (hPL : P ≤ L) (hm_pos : 0 < m)
    (hpeak : ∀ k, P ≤ k → k ≤ m →
      (1 + 1 / (m : ℝ) ^ 2) * mu_seq a (c_w d w) k <
        mu_seq a (c_w d w) (m + 1)) :
    ((∏ k ∈ Finset.Icc P m, (a k : ℝ)) ^ (max_weight_W d w)) /
      weighted_product_x d w a L ≤
      ((a (m + 1) : ℝ)) ^ (-(1 : ℝ) / ((m : ℝ) ^ 2 + 1)) := by
  sorry_using [c_w_gt_one_and_root]

/-! ### Case lemmas for the analytic proposition -/

@[blueprint "lem:prop-case-A"
  (statement := /-- Assume the standing hypotheses
    \cref{def:erdos-graham-hypotheses}. Set $\alpha := (\tau - \eta)/(1 + \tau)$ and
    $M := \lceil 2/\alpha \rceil$. If there exist infinitely many indices $N \in \mathbb{N}$
    with
    \[ x_{N} \;\ge\; (D_{N})^{M}, \]
    using $x_n$ from \cref{def:weighted-product-x} and $D_N$ from \cref{def:D-N-seq}, then
    \[ \liminf_{N \to \infty}\, D_{N}\, r_{N} \;=\; 0, \]
    where $r_N$ is from \cref{def:tail-r-N}. -/)
  (proof := /-- By the standing hypotheses (\cref{def:erdos-graham-hypotheses}), the bounds
    $b(n) \le n^{\eta}$ and $x_n \ge n^{1+\tau}$ hold for all sufficiently large $n$, and the
    sequence $\{x_n\}$ is non-decreasing on the relevant range. Apply
    \cref{lem:dyadic-poly-bound} with $y_k := b(k)$ and the same exponents $\eta, \tau$:
    setting the lower index to $N$ and letting the upper index tend to $\infty$ yields, for
    every sufficiently large $N$,
    \[ r_{N} \;=\; \sum_{n=N}^{\infty} \frac{b(n)}{x_{n}}
       \;\ll_{\eta, \tau}\; \frac{1}{x_{N}^{\, \alpha}},
       \qquad \alpha := \frac{\tau - \eta}{1 + \tau} > 0. \]
    Now, for every $N$ in the case-(A) subsequence, $x_N \ge D_N^{M}$ implies
    \[ D_{N}\, r_{N} \;\ll\; \frac{D_{N}}{x_{N}^{\,\alpha}}
       \;\le\; \frac{x_{N}^{\,1/M}}{x_{N}^{\,\alpha}}
       \;=\; x_{N}^{\,1/M - \alpha}. \]
    Since $1/M \le \alpha/2$ (by $M \ge 2/\alpha$) and $x_N \to \infty$ along the
    subsequence, the right-hand side tends to $0$. Hence the liminf of $D_N r_N$ along this
    subsequence is $0$, which forces $\liminf_{N \to \infty} D_N r_N = 0$. -/)
  (title := /-- Case (A) of Proposition~\ref{lem:erdos1051-liminf-zero} -/)
  (latexEnv := "lemma")]
lemma prop_case_A
    (d : ℕ) (w : ℕ → ℕ) (a b : ℕ → ℕ) (η τ : ℝ)
    (hyp : erdos_graham_hypotheses d w a b η τ)
    (hcase_A : ∀ N₀ : ℕ, ∃ N, N₀ ≤ N ∧
      ((D_N_seq d w a N : ℝ)) ^ (Nat.ceil ((2 : ℝ) / ((τ - η) / (1 + τ)))) ≤
        weighted_product_x d w a N) :
    Filter.liminf
      (fun N : ℕ => (D_N_seq d w a N : ℝ) * tail_r_N d w a b N)
      Filter.atTop = 0 := by
  sorry_using [dyadic_poly_bound]

@[blueprint "lem:prop-case-B"
  (statement := /-- Assume the standing hypotheses \cref{def:erdos-graham-hypotheses}. If
    $a(n) \ge e^{n}$ for every $n \in \mathbb{N}$, then
    \[ \liminf_{N \to \infty}\, D_{N}\, r_{N} \;=\; 0, \]
    where $D_N$ is from \cref{def:D-N-seq} and $r_N$ from \cref{def:tail-r-N}. -/)
  (proof := /-- Set $\delta_n := 1/(n+1)^{2}$ for every $n \in \mathbb{N}$, which is summable
    and strictly positive. By the standing limsup hypothesis on $\mu_n := \log a(n) / c^{n}$
    (with $c := c_{\mathbf{w}}$ from \cref{def:c-w}), \cref{lem:borel-peak-set-infinite}
    yields an infinite peak-index set $\mathcal{P}$ with $\mu_{N+1} \to \infty$ along
    $\mathcal{P} \ni N \to \infty$.
    Take a large $N \in \mathcal{P}$. Since $w_{d-1} \ge 1$ by the standing hypotheses and
    $a(n) \ge e^{n}$ by assumption, every weighted product satisfies
    $x_{n} \ge a(n + d - 1)^{w_{d-1}} \ge e^{n + d - 1} \ge e^{n}$.
    Apply \cref{lem:dyadic-exp-bound} with $y_k := b(k)$, lower index $N$, and the upper
    index tending to infinity:
    \[ r_{N} \;\ll_{\eta}\; \frac{(\log x_{N})^{1+\eta}}{x_{N}}. \]
    Apply \cref{lem:local-peak-bound} with $P = 0$, $L = N - d + 2$, and $m = N$
    (using the peak property of $N \in \mathcal{P}$):
    \[ \frac{D_{N}}{x_{N - d + 2}}
       \;=\; \frac{(\,\prod_{k=0}^{N+d-2} a(k)\,)^{W}}{x_{N - d + 2}}
       \;\le\; a(N+1)^{-1/(N^{2}+1)}. \]
    Combining,
    \[ \log(D_{N} r_{N})
       \;\le\; -\,\frac{\log a(N+1)}{N^{2}+1}\, +\, (1 + \eta) \log\log x_{N}\, +\, O(1). \]
    Since $\log x_{N} \le \bigl(\sum_{j} w_j\bigr) \log a(N + d - 1)$ and
    $\log a(N+1) = c^{N+1}\, \mu_{N+1}$, we have
    $\log\log x_{N} \le \log\log a(N+d-1) + O(1) \ll N + \log \mu_{N+1}$. Therefore
    \[ \log(D_{N} r_{N})
       \;\le\; -\,\frac{c^{N+1}\, \mu_{N+1}}{N^{2}+1}\, +\, O(N)\, +\, O(\log \mu_{N+1}), \]
    which tends to $-\infty$ as $\mathcal{P} \ni N \to \infty$, because $c > 1$ and
    $\mu_{N+1} \to \infty$ along $\mathcal{P}$. Hence $D_N r_N \to 0$ along $\mathcal{P}$,
    proving $\liminf_{N \to \infty} D_N r_N = 0$. -/)
  (title := /-- Case (B) of Proposition~\ref{lem:erdos1051-liminf-zero} -/)
  (latexEnv := "lemma")]
lemma prop_case_B
    (d : ℕ) (w : ℕ → ℕ) (a b : ℕ → ℕ) (η τ : ℝ)
    (hyp : erdos_graham_hypotheses d w a b η τ)
    (hcase_B : ∀ n : ℕ, Real.exp (n : ℝ) ≤ (a n : ℝ)) :
    Filter.liminf
      (fun N : ℕ => (D_N_seq d w a N : ℝ) * tail_r_N d w a b N)
      Filter.atTop = 0 := by
  sorry_using [dyadic_exp_bound, local_peak_bound, borel_peak_set_infinite]

@[blueprint "lem:prop-case-C"
  (statement := /-- Assume the standing hypotheses \cref{def:erdos-graham-hypotheses}. Set
    $\alpha := (\tau - \eta)/(1 + \tau)$ and $M := \lceil 2/\alpha \rceil$. If
    \begin{itemize}
    \item for all sufficiently large $n \in \mathbb{N}$, $x_{n} < (D_{n})^{M}$, and
    \item there exist infinitely many $n \in \mathbb{N}$ with $a(n) < e^{n}$,
    \end{itemize}
    then
    \[ \liminf_{N \to \infty}\, D_{N}\, r_{N} \;=\; 0, \]
    where $D_N$ is from \cref{def:D-N-seq} and $r_N$ from \cref{def:tail-r-N}. -/)
  (proof := /-- Set $\delta_n := 1/(n+1)^{2}$, which is summable and strictly positive. By the
    standing limsup hypothesis, \cref{lem:borel-peak-set-infinite} produces an infinite
    peak-index set $\mathcal{P}$ on which $\mu_{N+1} \to \infty$.
    Discard finitely many indices so that $x_{n+1} < D_{n}^{M}$ holds throughout. Combined
    with $a(n+1) \le x_{n+1}$ and the definition of $D_n$, this yields the iteration
    $D_{n+k} \le D_{n}^{A^{k}}$ for $k \ge 1$, where
    $A := \max\{MW + 1, \prod_n (1 + \delta_n), W \sup_{x \ge 1} x^{2}/c^{x}\}$. The supremum is
    finite because, by \cref{lem:c-w-gt-one-and-root}, $c = c_{\mathbf{w}} > 1$.
    Take any sufficiently large $R \in \mathcal{P}$ with $c^{R+1} > R+1$ and $\mu_{R+1} > 1$,
    so that $\log a(R+1) = c^{R+1}\, \mu_{R+1} > R+1$, hence $a(R+1) > e^{R+1}$. Let
    $P = P(R) \le R$ be the largest index with $a(P) < e^{P}$, which exists by the case-(C)
    assumption that $a(n) < e^{n}$ infinitely often. Then
    \[ a(n) \ge e^{n} \quad \text{for } P + 1 \le n \le R + 1, \qquad
       D_{P} \le a(P)^{P W} \le e^{P^{2} W}. \]
    Combined with the iteration $D_{n+k} \le D_{n}^{A^{k}}$ this gives
    $\mu_{P + k} = \log a(P+k)/c^{P+k} \le (P^{2} W / c^{P}) (A/c)^{k}$.
    Since $A \ge W \sup_{x \ge 1} x^{2}/c^{x}$, every large $P$ satisfies
    $\mu_{P+k} \le A^{k+1}$ for $k \ge 1$.
    Now consider the set of \emph{local peaks},
    \[ \mathcal{P}^{\ast} := \bigl\{\, m \in [P+d, R] \cap \mathbb{N} :
       \mu_{m+1} > 1 \text{ and } \mu_{m+1} > (1 + \delta_{m})\,
       \max_{P \le k \le m} \mu_{k}\, \bigr\}. \]
    Since $R \in \mathcal{P}$ and $\mu_{R+1} > 1$, we have $R \in \mathcal{P}^{\ast}$. Let
    $Q = Q(R)$ be the smallest element of $\mathcal{P}^{\ast}$. By minimality and induction
    one obtains $\mu_{P+d+\ell} \le A^{d+2}$ for $1 \le \ell \le Q - P - d$, so
    $\max_{P \le k \le Q} \mu_{k} \le A^{d+2}$ and $\mu_{Q+1} > (1 + \delta_{Q})\, \max_{P \le k \le Q} \mu_{k}$
    with $\mu_{Q+1} > 1$, while also $Q(R) \to \infty$ as $\mathcal{P} \ni R \to \infty$.
    Split
    \[ D_{Q}\, r_{Q} \;=\; \underbrace{D_{Q}\, \sum_{k=Q}^{R-1} \frac{b(k)}{x_{k}}}_{=: \Sigma_{1}(R)}
       \;+\; \underbrace{D_{Q}\, \sum_{k=R}^{\infty} \frac{b(k)}{x_{k}}}_{=: \Sigma_{2}(R)}. \]
    \emph{Estimate for $\Sigma_{1}(R)$.} Because of $a(n) \ge e^{n}$ on $[P+1, R+1]$,
    $x_{n} \ge a(n+d-1) \ge e^{n}$ on the relevant range, so
    \cref{lem:dyadic-exp-bound} applies and gives
    $\Sigma_{1}(R) \ll D_{Q} (\log x_{Q})^{1+\eta} / x_{Q}$. By the peak property of $Q$ we
    apply \cref{lem:local-peak-bound} with $P, L = Q - d + 2$, and $m = Q$, then combine with
    $D_{P} \le e^{P^{2} W}$ to get
    \[ \log \frac{D_{Q}}{x_{Q - d + 2}}
       \;\le\; -\,\frac{c^{Q+1}\, \mu_{Q+1}}{Q^{2}+1}\, +\, P^{2} W. \]
    The bound $\mu_{Q+1} \le A^{Q-P+2}$ from the iteration gives
    $\log\log x_{Q} = O(Q)$. Thus
    \[ \log \Sigma_{1}(R)
       \;\le\; -\,\frac{c^{Q+1}}{Q^{2}+1}\, +\, O(Q^{2}), \]
    which tends to $-\infty$ as $\mathcal{P} \ni R \to \infty$ (since $Q = Q(R) \to \infty$
    and $c > 1$). Hence $\Sigma_{1}(R) \to 0$.
    \emph{Estimate for $\Sigma_{2}(R)$.} Since only the polynomial bound $x_{n} \ge n^{1+\tau}$
    is available beyond $R$, \cref{lem:dyadic-poly-bound} gives
    $\sum_{k=R}^{\infty} b(k)/x_{k} \ll x_{R}^{-\alpha}$. Using the bounds
    $\log(D_{Q}/D_{P}) = W \sum_{k=P+1}^{Q} c^{k} \mu_{k} \ll W A^{d+2} c^{Q}$ and
    $\log D_{P} \le P^{2} W$, we conclude $\log D_{Q} = O(c^{R})$. Since
    $\log x_{R} \ge \log a(R + d - 1) \ge \log a(R+1) = c^{R+1}\, \mu_{R+1}$ for the relevant
    range,
    \[ \log \Sigma_{2}(R) \;\le\; c^{R+1}\, \bigl(-\, \alpha\, \mu_{R+1} + O(1)\bigr), \]
    which tends to $-\infty$ as $\mathcal{P} \ni R \to \infty$. Hence $\Sigma_{2}(R) \to 0$.
    Combining, $D_{Q(R)}\, r_{Q(R)} \to 0$ as $\mathcal{P} \ni R \to \infty$, which yields
    $\liminf_{N \to \infty} D_{N} r_{N} = 0$. -/)
  (title := /-- Case (C) of Proposition~\ref{lem:erdos1051-liminf-zero} -/)
  (latexEnv := "lemma")]
lemma prop_case_C
    (d : ℕ) (w : ℕ → ℕ) (a b : ℕ → ℕ) (η τ : ℝ)
    (hyp : erdos_graham_hypotheses d w a b η τ)
    (hnot_A : ∀ᶠ N in Filter.atTop,
      weighted_product_x d w a N <
        ((D_N_seq d w a N : ℝ)) ^ (Nat.ceil ((2 : ℝ) / ((τ - η) / (1 + τ)))))
    (hnot_B : ∀ N₀ : ℕ, ∃ N, N₀ ≤ N ∧ (a N : ℝ) < Real.exp (N : ℝ)) :
    Filter.liminf
      (fun N : ℕ => (D_N_seq d w a N : ℝ) * tail_r_N d w a b N)
      Filter.atTop = 0 := by
  sorry_using [dyadic_poly_bound, dyadic_exp_bound, local_peak_bound,
    borel_peak_set_infinite, c_w_gt_one_and_root]

/-! ### The analytic core proposition and the main theorem -/

@[blueprint "lem:erdos1051-liminf-zero"
  (statement := /-- Assume the standing hypotheses \cref{def:erdos-graham-hypotheses}. Then
    \[ \liminf_{N \to \infty}\, D_{N}\, r_{N} \;=\; 0, \]
    where $D_N$ is from \cref{def:D-N-seq} and $r_N$ is from \cref{def:tail-r-N}. -/)
  (proof := /-- Set $M := \lceil 2/\alpha \rceil$ where $\alpha := (\tau - \eta)/(1+\tau)$. We
    perform a three-way case analysis on whether the following hold:
    \begin{itemize}
    \item \emph{Case (A):} there exist infinitely many $N \in \mathbb{N}$ with $x_{N} \ge (D_N)^{M}$;
    \item \emph{Case (B):} for every $n \in \mathbb{N}$, $a(n) \ge e^{n}$.
    \end{itemize}
    These are not mutually exclusive, but they exhaust the disjunction together with their
    joint negation:
    \begin{itemize}
    \item if (A) holds, the conclusion follows from \cref{lem:prop-case-A};
    \item if (B) holds, the conclusion follows from \cref{lem:prop-case-B};
    \item otherwise both (A) and (B) fail, which means $x_{n} < (D_n)^{M}$ for all
      sufficiently large $n$ and $a(n) < e^{n}$ infinitely often, and the conclusion follows
      from \cref{lem:prop-case-C}.
    \end{itemize} -/)
  (title := /-- Vanishing Liminf: $\liminf_N D_N r_N = 0$ -/)
  (latexEnv := "lemma")]
lemma erdos1051_liminf_zero
    (d : ℕ) (w : ℕ → ℕ) (a b : ℕ → ℕ) (η τ : ℝ)
    (hyp : erdos_graham_hypotheses d w a b η τ) :
    Filter.liminf
      (fun N : ℕ => (D_N_seq d w a N : ℝ) * tail_r_N d w a b N)
      Filter.atTop = 0 := by
  sorry_using [prop_case_A, prop_case_B, prop_case_C]

@[blueprint "thm:erdos1051-gen"
  (statement := /-- Fix a positive integer $d$ and a tuple of non-negative integers
    $(w_0, w_1, \dots, w_{d-1})$ with $w_{d-1} \ge 1$. Let $c_{\mathbf{w}}$ be the constant
    from \cref{def:c-w}. Let $\{a_n\}_{n=0}^{\infty}$ and $\{b_n\}_{n=0}^{\infty}$ be sequences
    of positive integers, with $\{a_n\}$ monotonically (non-strictly) increasing. Assume there
    exist real numbers $0 < \eta < \tau$ such that, for all sufficiently large $n$,
    \[ b_{n} \le n^{\eta}, \qquad
       a_{n}^{w_0}\, a_{n+1}^{w_1} \cdots a_{n+d-1}^{w_{d-1}} \;\ge\; n^{1+\tau}, \]
    and assume
    \[ \limsup_{n \to \infty}\, \frac{\log a_{n}}{c_{\mathbf{w}}^{\,n}} \;=\; +\infty. \]
    Then the infinite series
    \[ S_{\mathbf{w}}\bigl(\{a_n\},\{b_n\}\bigr)
       \;=\; \sum_{n=0}^{\infty} \frac{b_{n}}{a_{n}^{w_0}\, a_{n+1}^{w_1} \cdots a_{n+d-1}^{w_{d-1}}} \]
    is irrational. -/)
  (proof := /-- For every $N \in \mathbb{N}$, the partial sum $\sum_{n=0}^{N-1} b(n)/x_{n}$
    has the property that $D_{N} \cdot \sum_{n=0}^{N-1} b(n)/x_{n}$ is a non-negative integer,
    because $D_{N} = \prod_{k=0}^{N+d-2} a(k)^{W}$ contains, with non-negative residual
    exponent $W - w_{j}$, every factor $a(k)$ that appears in any $x_{n}$ for $n \le N - 1$.
    By \cref{lem:erdos1051-liminf-zero},
    \[ \liminf_{N \to \infty}\, D_{N}\, r_{N} \;=\; 0, \]
    where $r_{N}$ is the tail $\sum_{n \ge N} b(n)/x_{n}$. The hypothesis on $b_n$ being
    positive integers and $x_n \ge n^{1+\tau}$ implies that the rational sequence
    $z_n := b_n/x_n$ is non-negative, has $z_n > 0$ for all $n$, and is summable with sum
    $S = S_{\mathbf{w}}\bigl(\{a_n\},\{b_n\}\bigr) \in \mathbb{R}$. We may now apply
    \cref{lem:mahler-irrationality-criterion} to the sequence $\{z_n\}$ with the integer
    sequence $\{D_N\}$, yielding the irrationality of $S$. -/)
  (title := /-- Theorem: Irrationality of the General Series $S_{\mathbf{w}}$ -/)
  (latexEnv := "theorem")]
theorem erdos1051_gen
    (d : ℕ) (w : ℕ → ℕ) (a b : ℕ → ℕ) (η τ : ℝ)
    (hyp : erdos_graham_hypotheses d w a b η τ) :
    Irrational (S_w_series d w a b) := by
  sorry_using [erdos1051_liminf_zero, mahler_irrationality_criterion]

/-! ### Negative direction: construction of rational examples -/

@[blueprint "lem:negative-set-of-sums-contains-rational"
  (statement := /-- Fix a positive integer $d$ and a weight tuple $(w_0, \dots, w_{d-1})$
    with $w_{d-1} \ge 1$. Let $\{\beta_n\}_{n=0}^{\infty}$ and $\{\gamma_n\}_{n=0}^{\infty}$
    be monotonically increasing sequences of positive integers with $\beta_n \le \gamma_n$
    for every $n$, and assume:
    \begin{itemize}
    \item $\sum_{n=0}^{\infty} 1/(\beta_n^{w_0} \beta_{n+1}^{w_1} \cdots \beta_{n+d-1}^{w_{d-1}}) < \infty$;
    \item $\lim_{n \to \infty} \beta_n / \gamma_n = 0$;
    \item $\lim_{n \to \infty}\, \bigl(\beta_{n}/\gamma_{n+1}\bigr)^{w_0} \cdots
      \bigl(\beta_{n+d-2}/\gamma_{n+d-1}\bigr)^{w_{d-2}}\,
      \bigl(\beta_{n+d-1}/\beta_{n+d}\bigr)^{w_{d-1}}\, \beta_{n+d-1} = +\infty$.
    \end{itemize}
    Then there exist a sequence of positive integers $\{a_n\}_{n=0}^{\infty}$ with
    $\beta_n \le a_n \le \gamma_n$ for every $n$, and a rational number $q \in \mathbb{Q}$,
    such that $S_{\mathbf{w}}\bigl(\{a_n\},\{1\}\bigr) = q$, where $S_{\mathbf{w}}$ is from
    \cref{def:S-w-series} with $b_n \equiv 1$. -/)
  (proof := /-- Set $J_n := [\beta_n, \gamma_n] \cap \mathbb{N}$ for every $n$. We claim
    there exists $M \in \mathbb{N}$ such that, for every $N \ge M$ and every choice of
    $a_n \in J_n$ for $n \le N$, the closed interval
    \[ I_{a_1, \dots, a_N} :=
       \bigl[\,S(a_0, \dots, a_N, \gamma_{N+1}, \gamma_{N+2}, \dots),\,
              S(a_0, \dots, a_N, \beta_{N+1}, \beta_{N+2}, \dots)\,\bigr] \]
    equals the union, over $a_{N+1} \in J_{N+1}$, of the analogous intervals
    $I_{a_0, \dots, a_N, a_{N+1}}$, where $S(a_0, a_1, \dots)$ stands for $S_{\mathbf{w}}$
    applied to the indicated sequence.
    To prove the claim, it suffices to show that, for all sufficiently large $N$ and all
    $a_n \in J_n$ for $n \le N+1$ with $a_{N+1} \ne \gamma_{N+1}$, one has
    \[ S(a_0, \dots, a_N, a_{N+1}, \gamma_{N+2}, \dots)
       \;\le\; S(a_0, \dots, a_N, a_{N+1} + 1, \beta_{N+2}, \dots), \]
    which guarantees that the $J_{N+1}$-indexed intervals fully cover the parent interval.
    Comparing only the two terms with indices $n = N - d + 2$ and $n = N - d + 3$ in each
    series (the others provide an inequality in the same direction by monotonicity), one
    finds, after rearrangement, that the inequality is equivalent to
    \[ \Bigl(\frac{a_{N-d+2}}{a_{N-d+3}}\Bigr)^{w_0} \!\!\cdots
       \Bigl(\frac{a_{N}}{a_{N+1}}\Bigr)^{w_{d-2}}
       \Bigl(\frac{a_{N+1}}{\beta_{N+2}}\Bigr)^{w_{d-1}}\, a_{N+1}
       \;\ge\; a_{N+1}\frac{1 - (a_{N+1}/(a_{N+1}+1))^{w_{d-1}}}
              {(a_{N+1}/(a_{N+1}+1))^{w_{d-2}} - (\beta_{N+2}/\gamma_{N+2})^{w_{d-1}}}. \]
    The right-hand side is bounded above by a finite constant depending only on $\mathbf{w}$,
    using $\lim x (1 - (x/(x+1))^{w_{d-1}}) = w_{d-1}$ and the second hypothesis
    $\beta_n/\gamma_n \to 0$. The left-hand side is at least
    \[ \Bigl(\frac{\beta_{N-d+2}}{\gamma_{N-d+3}}\Bigr)^{w_0} \!\!\cdots
       \Bigl(\frac{\beta_{N}}{\gamma_{N+1}}\Bigr)^{w_{d-2}}
       \Bigl(\frac{\beta_{N+1}}{\beta_{N+2}}\Bigr)^{w_{d-1}}\, \beta_{N+1}, \]
    which converges to $+\infty$ as $N \to \infty$ by the third hypothesis. Hence the
    inequality holds for all sufficiently large $N$, proving the claim and completing the
    construction.
    By the above, the set of values $S_{\mathbf{w}}\bigl(\{a_n\},\{1\}\bigr)$, as
    $a_n$ ranges over $J_n$, equals a finite union of non-degenerate closed bounded
    intervals; in particular, this set contains a rational number. We choose any such
    rational $q$ and a corresponding integer sequence $\{a_n\}$ with $\beta_n \le a_n \le
    \gamma_n$ realizing $q$. -/)
  (title := /-- The Set of Sums Contains a Rational Number -/)
  (latexEnv := "lemma")]
lemma negative_set_of_sums_contains_rational
    (d : ℕ) (w : ℕ → ℕ) (hd : 0 < d) (hw : 0 < w (d - 1))
    (β γ : ℕ → ℕ)
    (hβ_pos : ∀ n, 0 < β n) (hβγ : ∀ n, β n ≤ γ n)
    (hβ_mono : Monotone β) (hγ_mono : Monotone γ)
    (h_summable : Summable
      (fun n : ℕ => (1 : ℝ) /
        ∏ j ∈ Finset.range d, ((β (n + j) : ℝ)) ^ (w j)))
    (h_lim_ratio : Filter.Tendsto
      (fun n : ℕ => (β n : ℝ) / γ n) Filter.atTop (nhds 0))
    (h_cond_limit : Filter.Tendsto
      (fun n : ℕ =>
        (∏ j ∈ Finset.range (d - 1),
          ((β (n + j) : ℝ) / γ (n + j + 1)) ^ (w j)) *
        (((β (n + d - 1) : ℝ) / β (n + d)) ^ (w (d - 1))) *
        (β (n + d - 1) : ℝ))
      Filter.atTop Filter.atTop) :
    ∃ q : ℚ, ∃ a : ℕ → ℕ,
      (∀ n, β n ≤ a n ∧ a n ≤ γ n) ∧
      S_w_series d w a (fun _ => 1) = (q : ℝ) := by
  sorry

@[blueprint "thm:erdos1051-construction"
  (statement := /-- Fix a positive integer $d$ and a tuple of non-negative integers
    $(w_0, w_1, \dots, w_{d-1})$ with $w_{d-1} \ge 1$. Let $\tilde{c}_{\mathbf{w}}$ be the
    constant from \cref{def:tilde-c-w}, i.e., the largest positive real root of
    $\widetilde{P}_{\mathbf{w}}$ from \cref{def:poly-tilde-P-w}. For every real $C \in (1, \infty)$,
    there exists a strictly increasing sequence of positive integers $\{a_n\}_{n=0}^{\infty}$
    with
    \[ \lim_{n \to \infty} a_{n}^{1 / \tilde{c}_{\mathbf{w}}^{\,n}} \;=\; C, \qquad
       \sum_{n=0}^{\infty} \frac{1}{a_{n}^{w_0} a_{n+1}^{w_1} \cdots a_{n+d-1}^{w_{d-1}}} \in \mathbb{Q}. \] -/)
  (proof := /-- Denote $c := \tilde{c}_{\mathbf{w}}$; by \cref{lem:tilde-c-w-gt-one-and-root},
    $c > 1$ and $\widetilde{P}_{\mathbf{w}}(c) = 0$, the latter equivalent to
    $(c - 1) \sum_{j=0}^{d-1} w_{j}\, c^{j} - c^{d-1} = 0$.
    For the given $C > 1$, set
    \[ \beta_{n} := \lfloor C^{c^{n} + n^{2} + 1} \rfloor, \qquad
       \gamma_{n} := \lfloor C^{c^{n} + n^{2} + n} \rfloor \]
    for every $n \in \mathbb{N}$. Both sequences are monotonically increasing positive
    integers, $\beta_n \le \gamma_n$, and
    \[ \frac{\beta_{n}}{\gamma_{n}} \approx C^{1 - n} \to 0, \qquad
       \frac{1}{\beta_{n}^{w_0} \cdots \beta_{n+d-1}^{w_{d-1}}}
       \le \text{summable geometric series}, \]
    so the first two hypotheses of \cref{lem:negative-set-of-sums-contains-rational} are
    satisfied. For the third, the limit in question equals
    \[ \lim_{n \to \infty} C^{\sum_{j=0}^{d-1} w_{j}\, (c^{n+j} - c^{n+j+1})\, +\, c^{n+d-1}\, +\, n^{2}\, +\, O(n)}
       \;=\; \lim_{n \to \infty} C^{\, c^{n}\, [-\,(c-1) \sum_{j} w_{j}\, c^{j}\, +\, c^{d-1}]\, +\, n^{2}\, +\, O(n)}, \]
    and by the defining equation $(c-1) \sum w_j c^{j} = c^{d-1}$ the bracketed
    coefficient of $c^{n}$ vanishes, leaving $\lim_{n} C^{n^{2} + O(n)} = +\infty$.
    \cref{lem:negative-set-of-sums-contains-rational} then produces an integer sequence
    $\{a_n\}$ with $\beta_n \le a_n \le \gamma_n$ and
    $S_{\mathbf{w}}\bigl(\{a_n\}, \{1\}\bigr) \in \mathbb{Q}$.
    Such a sequence satisfies $a_n^{1/c^n} \to C$, since
    $\beta_n^{1/c^n}, \gamma_n^{1/c^n} \to C$ by direct computation. The sequence is strictly
    increasing for all $n$ large enough that $\gamma_n < \beta_{n+1}$. Modifying finitely many
    initial terms (e.g., by setting $a_n := n + 1$ on the initial segment) does not change
    the sum or the asymptotic, so we may assume $\{a_n\}$ is strictly increasing throughout
    while preserving the limit and the rationality. -/)
  (title := /-- Theorem: Negative Construction Achieving the Critical Growth -/)
  (latexEnv := "theorem")]
theorem erdos1051_construction
    (d : ℕ) (w : ℕ → ℕ) (hd : 0 < d) (hw : 0 < w (d - 1))
    (C : ℝ) (hC : 1 < C) :
    ∃ a : ℕ → ℕ,
      StrictMono a ∧ (∀ n, 0 < a n) ∧
      Filter.Tendsto
        (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / (tilde_c_w d w) ^ n))
        Filter.atTop (nhds C) ∧
      ∃ q : ℚ, S_w_series d w a (fun _ => 1) = (q : ℝ) := by
  sorry_using [negative_set_of_sums_contains_rational, tilde_c_w_gt_one_and_root]

/-! ### Application theorems: sharp T1, sharp T2, and the Erd\H{o}s--Graham question -/

@[blueprint "thm:erdos1051-sharp-T1"
  (statement := /-- Fix a positive integer $d$ and let $\psi_d$ be from \cref{def:psi-d},
    i.e., the unique real $\psi > 1$ satisfying $\psi^{d} = \psi^{d-1} + 1$. If a
    monotonically (non-strictly) increasing sequence of positive integers
    $\{a_n\}_{n=0}^{\infty}$ satisfies
    \[ \lim_{n \to \infty} a_{n}^{1 / \psi_{d}^{\,n}} \;=\; +\infty, \]
    then the infinite series
    \[ \sum_{n=0}^{\infty} \frac{1}{a_{n}\, a_{n+1} \cdots a_{n+d-1}} \]
    is irrational. -/)
  (proof := /-- We apply \cref{thm:erdos1051-gen} with the all-ones weight tuple
    $w \equiv 1$ and constant sequence $b_n \equiv 1$. By \cref{lem:psi-d-eq-c-w-of-ones},
    $\psi_d = c_{\mathbf{w}}$ for $w \equiv 1$, so the limsup hypothesis
    $\limsup \log a_n / c_{\mathbf{w}}^{\,n} = +\infty$ is implied by the limit
    $\log a_n / \psi_d^{\,n} \to +\infty$ given.
    The polynomial-bound hypothesis $a_n^{w_0} \cdots a_{n+d-1}^{w_{d-1}} = a_n a_{n+1}
    \cdots a_{n+d-1} \ge n^{1+\tau}$ holds for all sufficiently large $n$ with any fixed
    $\tau > 0$ (in particular $\tau > \eta = 0$): indeed, the limit
    $a_n^{1/\psi_d^{\,n}} \to +\infty$ forces $a_n \to +\infty$, so for every $\tau > 0$ and
    all large $n$, $a_n \ge n^{1 + \tau}$, hence $a_n a_{n+1} \cdots a_{n+d-1} \ge
    a_{n}^{d} \ge n^{1+\tau}$.
    The constant sequence $b_n \equiv 1 \le n^{0}$ gives $\eta = 0$. We bundle these into
    the structure \cref{def:erdos-graham-hypotheses} with parameters $\eta := 0$ and any
    fixed $\tau > 0$, then apply \cref{thm:erdos1051-gen} to conclude. -/)
  (title := /-- Theorem 1.2(T1): Sharp Irrationality with All-Ones Weights -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_T1
    (d : ℕ) (hd : 0 < d) (a : ℕ → ℕ)
    (ha_pos : ∀ n, 0 < a n) (ha_mono : Monotone a)
    (h_lim : Filter.Tendsto
      (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / (psi_d d) ^ n))
      Filter.atTop Filter.atTop) :
    Irrational (S_w_series d (fun _ => 1) a (fun _ => 1)) := by
  sorry_using [erdos1051_gen, psi_d_eq_c_w_of_ones]

@[blueprint "thm:erdos1051-sharp-T2"
  (statement := /-- Fix a positive integer $d$ and let $\psi_d$ be from \cref{def:psi-d}.
    For every real $C \in (1, \infty)$, there exists a strictly increasing sequence of
    positive integers $\{a_n\}_{n=0}^{\infty}$ with
    \[ \lim_{n \to \infty} a_{n}^{1 / \psi_{d}^{\,n}} \;=\; C \]
    and
    \[ \sum_{n=0}^{\infty} \frac{1}{a_{n}\, a_{n+1} \cdots a_{n+d-1}} \;\in\; \mathbb{Q}. \] -/)
  (proof := /-- Apply \cref{thm:erdos1051-construction} with the all-ones weight tuple
    $w \equiv 1$. For $w \equiv 1$ we have $\widetilde{P}_{\mathbf{w}}(x) = (x-1)
    \sum_{j=0}^{d-1} x^{j} - x^{d-1} = (x^{d} - 1) - x^{d-1} = x^{d} - x^{d-1} - 1$, which
    coincides with the polynomial defining $\psi_d$. By
    \cref{lem:psi-d-eq-c-w-of-ones} (combined with the corresponding identification for
    $\widetilde{P}_{\mathbf{w}}$ when $W = 1$), $\tilde{c}_{\mathbf{w}} = \psi_d$ for
    $w \equiv 1$. Hence \cref{thm:erdos1051-construction} produces a strictly increasing
    sequence of positive integers $\{a_n\}$ with $a_n^{1/\psi_d^{\,n}} \to C$ and
    $\sum 1/(a_n a_{n+1} \cdots a_{n+d-1}) \in \mathbb{Q}$. -/)
  (title := /-- Theorem 1.2(T2): Sharp Counterexample at the Critical Growth -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_T2
    (d : ℕ) (hd : 0 < d) (C : ℝ) (hC : 1 < C) :
    ∃ a : ℕ → ℕ,
      StrictMono a ∧ (∀ n, 0 < a n) ∧
      Filter.Tendsto
        (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / (psi_d d) ^ n))
        Filter.atTop (nhds C) ∧
      ∃ q : ℚ, S_w_series d (fun _ => 1) a (fun _ => 1) = (q : ℝ) := by
  sorry_using [erdos1051_construction, psi_d_eq_c_w_of_ones]

@[blueprint "lem:liminf-rpow-gt-one-implies-tendsto-infty-at-smaller-base"
  (statement := /-- Let $\theta < b$ be real numbers with $1 < \theta$, and let
    $\{a_n\}_{n=0}^{\infty}$ be a sequence of positive integers. If
    \[ \liminf_{n \to \infty}\, a_{n}^{1/b^{\,n}} \;>\; 1, \]
    then
    \[ \lim_{n \to \infty}\, a_{n}^{1/\theta^{\,n}} \;=\; +\infty. \] -/)
  (proof := /-- Suppose $\liminf a_n^{1/b^{\,n}} > 1$. Then there exist $\varepsilon > 0$ and
    $N_0 \in \mathbb{N}$ such that, for every $n \ge N_0$,
    $a_n^{1/b^{\,n}} \ge 1 + \varepsilon$, equivalently, $\log a_n \ge b^{\,n} \log(1+\varepsilon)$.
    For every $n \ge N_0$ this gives
    \[ a_{n}^{1/\theta^{\,n}}
       \;=\; \exp\!\Bigl(\frac{\log a_n}{\theta^{\,n}}\Bigr)
       \;\ge\; \exp\!\Bigl(\Bigl(\frac{b}{\theta}\Bigr)^{n} \log(1 + \varepsilon)\Bigr). \]
    Since $b/\theta > 1$ and $\log(1 + \varepsilon) > 0$, the exponent tends to $+\infty$ as
    $n \to \infty$, hence $a_n^{1/\theta^{\,n}} \to +\infty$. -/)
  (title := /-- $\liminf > 1$ at Base $b$ Implies $\lim = +\infty$ at Smaller Base $\theta$ -/)
  (latexEnv := "lemma")]
lemma liminf_rpow_gt_one_implies_tendsto_infty_at_smaller_base
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n)
    (θ b : ℝ) (hθ : 1 < θ) (hθb : θ < b)
    (hliminf : 1 < Filter.liminf
      (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / b ^ n)) Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / θ ^ n))
      Filter.atTop Filter.atTop := by
  sorry

@[blueprint "thm:que-erdos1051"
  (statement := /-- (Erd\H{o}s--Graham, 1980.) If $\{a_n\}_{n=0}^{\infty}$ is a strictly
    increasing sequence of positive integers with
    \[ \liminf_{n \to \infty}\, a_{n}^{1/2^{n}} \;>\; 1, \]
    then the infinite series
    \[ \sum_{n=0}^{\infty} \frac{1}{a_{n}\, a_{n+1}} \]
    is irrational. -/)
  (proof := /-- Specialize \cref{thm:erdos1051-sharp-T1} to $d = 2$. Then $\psi_2$ is the
    unique $\psi > 1$ satisfying $\psi^{2} = \psi + 1$, namely the golden ratio
    $\phi := (1 + \sqrt{5})/2 \in (1, 2)$.
    By \cref{lem:liminf-rpow-gt-one-implies-tendsto-infty-at-smaller-base} with $\theta := \phi$
    and $b := 2$ (so $1 < \theta < b$), the hypothesis $\liminf a_n^{1/2^{n}} > 1$ implies
    $\lim a_n^{1/\phi^{n}} = +\infty$, i.e., $\lim a_n^{1/\psi_2^{n}} = +\infty$. The
    sequence is strictly increasing of positive integers, hence in particular monotonically
    increasing, so \cref{thm:erdos1051-sharp-T1} yields the irrationality of
    $\sum 1/(a_n a_{n+1})$. -/)
  (title := /-- Erd\H{o}s--Graham Question (1980): Irrationality from the Double-Exponential
    Bound -/)
  (latexEnv := "theorem")]
theorem que_erdos1051
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (ha_strict : StrictMono a)
    (h_liminf : 1 < Filter.liminf
      (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) Filter.atTop) :
    Irrational (S_w_series 2 (fun _ => 1) a (fun _ => 1)) := by
  sorry_using [erdos1051_sharp_T1,
    liminf_rpow_gt_one_implies_tendsto_infty_at_smaller_base]
