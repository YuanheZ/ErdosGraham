import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 0

/-
Blueprint for: Irrationality of rapidly converging series
(a problem of Erdős and Graham, #1051).

Source: K. Barreto, J. Kang, S.-h. Kim, V. Kovač, S. Zhang,
"Irrationality of rapidly converging series: A problem of Erdős and Graham."

Targets (from `problem.txt`):
  T1 = `thm:erdos1051-sharp-irrat`: part (1) of Theorem `erdos1051-sharp`.
  T2 = `thm:erdos1051-sharp-rat`:   part (2) of Theorem `erdos1051-sharp`.
  T3 = `thm:erdos1051-gen`:         the weighted generalization.

Integer sequences are `a : ℕ → ℕ`, 0-indexed; the paper's shifts are absorbed
into equivalent Lean expressions.
-/

@[blueprint "lem:mahler-criterion"
  (statement := /--
Let $\{z_n\}_{n=0}^\infty$ be a sequence of non-negative real numbers with
$z_n > 0$ for infinitely many $n \in \mathbb{N}$, and let
$S \coloneq \sum_{n=0}^\infty z_n$ be finite. Let $\{D_N\}_{N=0}^\infty$ be
positive integers such that for every $N \in \mathbb{N}$ the quantity
$D_N \sum_{n=0}^{N-1} z_n$ is an integer. If
\[ \liminf_{N\to\infty} D_N \Bigl( S - \sum_{n=0}^{N-1} z_n \Bigr) = 0, \]
then $S$ is irrational.
  -/)
  (proof := /--
Argue by contradiction: suppose $S = p/q$ in lowest terms with $q \ge 1$.
For every $N \ge 0$,
\[ D_N \Bigl( S - \sum_{n=0}^{N-1} z_n \Bigr)
   = \frac{D_N p}{q} - D_N \sum_{n=0}^{N-1} z_n \]
is a rational whose denominator (in lowest terms) divides $q$, because
$D_N \sum_{n=0}^{N-1} z_n \in \mathbb{Z}$ by hypothesis and $D_N p/q$ has
denominator $q / \gcd(D_N p, q) \mid q$. Moreover, since $z_n \ge 0$
everywhere and $z_n > 0$ for infinitely many $n$, the tail
$\sum_{n=N}^\infty z_n$ is strictly positive for all $N$; hence
$D_N(S - \sum_{n=0}^{N-1} z_n) = D_N \sum_{n=N}^\infty z_n > 0$. A strictly
positive rational whose denominator divides $q$ is at least $1/q > 0$,
contradicting the assumed $\liminf = 0$. Therefore $S$ is irrational.
  -/)
  (title := /-- Mahler's Classical Irrationality Test -/)
  (latexEnv := "lemma")]
lemma mahler_criterion
    (S : ℝ) (z : ℕ → ℝ) (_hz_sum : HasSum z S)
    (_hz_nonneg : ∀ n, 0 ≤ z n)
    (_hz_pos_inf : ∃ᶠ n in Filter.atTop, 0 < z n)
    (D : ℕ → ℕ) (_hD_pos : ∀ N, 0 < D N)
    (_hD_partial_int : ∀ N, ∃ k : ℤ,
      (D N : ℝ) * ∑ n ∈ Finset.range N, z n = (k : ℝ))
    (_h_inf_zero : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      (D N : ℝ) * (S - ∑ n ∈ Finset.range N, z n) < ε) :
    Irrational S := by sorry

@[blueprint "lem:borel-peak-set-infinite"
  (statement := /--
Let $\{\delta_n\}_{n=0}^\infty$ and $\{\mu_n\}_{n=0}^\infty$ be sequences of
positive real numbers with $\sum_{n=0}^\infty \delta_n < \infty$ and
$\limsup_{n\to\infty} \mu_n = \infty$. Then the peak set
\[ \mathcal{P} \coloneq
   \bigl\{ m \in \mathbb{N} :
     (1 + \delta_m) \mu_n < \mu_{m+1}\ \text{for every}\ n \in \{0,\dots,m\}
   \bigr\} \]
is infinite.
  -/)
  (proof := /--
Assume for contradiction that $\mathcal{P}$ is finite, and let $n_0$ be its
largest element (take $n_0 = 0$ if $\mathcal{P} = \emptyset$). For every
integer $m \ge n_0 + 1$, the defining property of $\mathcal{P}$ fails at
$m$, so there is some $k \in \{0,\ldots,m\}$ with
$\mu_{m+1} \le (1 + \delta_m)\mu_k \le (1 + \delta_m)\max_{0\le j\le m} \mu_j$.
Iterating this from $m = n_0 + 1$ upward yields, for all $m \ge n_0 + 1$,
\[ \mu_{m+1} \le \Bigl(\max_{0 \le j \le n_0+1} \mu_j\Bigr) \cdot
   \prod_{k = n_0+1}^m (1 + \delta_k)
   \le \Bigl(\max_{0 \le j \le n_0+1} \mu_j\Bigr) \cdot
   \prod_{k = 0}^\infty (1 + \delta_k). \]
The infinite product converges, since
$\prod_{k=0}^\infty (1 + \delta_k) \le \exp\bigl(\sum_{k=0}^\infty \delta_k\bigr)
< \infty$, so $\{\mu_n\}$ is bounded above. This contradicts
$\limsup_{n\to\infty}\mu_n = \infty$.
  -/)
  (title := /-- Borel's Infinite-Peaks Lemma (Erdős–Borel) -/)
  (latexEnv := "lemma")]
lemma borel_peak_set_infinite
    (δ μ : ℕ → ℝ)
    (_hδ_pos : ∀ n, 0 < δ n)
    (_hμ_pos : ∀ n, 0 < μ n)
    (_hδ_sum : Summable δ)
    (_hμ_limsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M < μ n) :
    Set.Infinite {m : ℕ | ∀ n ≤ m, (1 + δ m) * μ n < μ (m + 1)} := by sorry

@[blueprint "lem:integral-weighted-pattern-poly"
  (statement := /--
Fix real numbers $\eta$ and $\tau$ with $0 \le \eta < \tau$. There exists a
finite constant $C_{\eta,\tau} > 0$ with the following property. Let
$x : \mathbb{N} \to \mathbb{R}$ be a monotonically increasing sequence with
$x_k \ge \mathrm{e}$ for every $k \in \mathbb{N}$, and let
$y : \mathbb{N} \to \mathbb{R}$ satisfy $0 \le y_k$ for every $k$ and
$y_k \le k^\eta$ for every $k \ge 1$. For any integers $1 \le Q < R$ with
$x_k \ge k^{1+\tau}$ for every $k \in \{Q,\dots,R\}$, one has
\[ \sum_{k = Q}^{R} \frac{y_k}{x_k}
   \le \frac{C_{\eta,\tau}}{x_Q^{(\tau - \eta)/(1 + \tau)}}. \]
  -/)
  (proof := /--
For every integer $j \ge 0$ set
$I(j) \coloneq \{k \in \{Q,\ldots,R\} : 2^j x_Q \le x_k \le 2^{j+1} x_Q\}$.
Since $x$ is monotone, the $I(j)$ partition $\{Q,\ldots,R\}$, whence
\[ \sum_{k=Q}^{R} \frac{y_k}{x_k}
   \le \sum_{j=0}^\infty \sum_{k \in I(j)} \frac{y_k}{x_k}
   \le \sum_{j=0}^\infty \frac{\sum_{k \in I(j)} y_k}{2^j x_Q}. \]
If $k \in I(j)$, then $k^{1+\tau} \le x_k \le 2^{j+1} x_Q$, so
$k \le (2^{j+1} x_Q)^{1/(1+\tau)}$ and hence
$\#I(j) \le (2^{j+1} x_Q)^{1/(1+\tau)}$. Also
$y_k^{1+\tau} \le k^{(1+\tau)\eta} \le x_k^\eta \le (2^{j+1}x_Q)^\eta$, so
$y_k \le (2^{j+1} x_Q)^{\eta/(1+\tau)}$. Hence
\[ \sum_{k \in I(j)} y_k \le (2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}. \]
Inserting this into the dyadic sum yields
\[ \sum_{k=Q}^{R} \frac{y_k}{x_k}
   \le \frac{1}{x_Q^{(\tau - \eta)/(1 + \tau)}}
   \sum_{j=0}^\infty \frac{2^{(j+1)(1+\eta)/(1+\tau)}}{2^j}. \]
The geometric series on the right converges because $\tau > \eta$, so its
sum is a constant $C_{\eta,\tau}$ depending only on $\eta, \tau$.
  -/)
  (title := /-- Dyadic Summation Bound under Polynomial Growth -/)
  (latexEnv := "lemma")]
lemma integral_weighted_pattern_poly
    (η τ : ℝ) (_hη : 0 ≤ η) (_hητ : η < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℕ → ℝ) (Q R : ℕ),
      (∀ k, Real.exp 1 ≤ x k) → Monotone x →
      (∀ k, 0 ≤ y k) → (∀ k, 1 ≤ k → y k ≤ (k : ℝ) ^ η) →
      1 ≤ Q → Q < R →
      (∀ k ∈ Finset.Icc Q R, (k : ℝ) ^ (1 + τ) ≤ x k) →
      ∑ k ∈ Finset.Icc Q R, y k / x k ≤
        C / (x Q) ^ ((τ - η) / (1 + τ)) := by sorry

@[blueprint "lem:integral-weighted-pattern-exp"
  (statement := /--
Fix a real number $\eta \ge 0$. There exists a finite constant
$C'_\eta > 0$ with the following property. Let
$x : \mathbb{N} \to \mathbb{R}$ be a monotonically increasing sequence with
$x_k \ge \mathrm{e}$ for every $k$, and let $y : \mathbb{N} \to \mathbb{R}$
satisfy $0 \le y_k$ for every $k$ and $y_k \le k^\eta$ for every $k \ge 1$.
For any integers $1 \le Q < R$ with $x_k \ge \mathrm{e}^k$ for every
$k \in \{Q,\dots,R\}$, one has
\[ \sum_{k=Q}^R \frac{y_k}{x_k}
   \le \frac{C'_\eta \cdot (\log x_Q)^{1+\eta}}{x_Q}. \]
  -/)
  (proof := /--
With $I(j)$ as in \cref{lem:integral-weighted-pattern-poly}, if
$k \in I(j)$, then $\mathrm{e}^k \le x_k \le 2^{j+1} x_Q$, so
$k \le \log(2^{j+1} x_Q) = (j+1)\log 2 + \log x_Q$, and consequently
$y_k \le k^\eta \le C_1 (j + \log x_Q)^\eta$ for a constant
$C_1$ depending only on $\eta$. The cardinality of $I(j)$ is at most
$\log(2^{j+1} x_Q) \le C_2 (j + \log x_Q)$, so
\[ \sum_{k \in I(j)} y_k \le C_3 \cdot (j + \log x_Q)^{1+\eta}, \]
with $C_3 = C_3(\eta)$. Summing over $j$ using the identity
$\sum_{j=0}^\infty (j+L)^{1+\eta}/2^j \ll L^{1+\eta}$ for $L \ge 1$ gives
\[ \sum_{k=Q}^R \frac{y_k}{x_k}
   \le \frac{1}{x_Q} \sum_{j=0}^\infty \frac{C_3 (j+\log x_Q)^{1+\eta}}{2^j}
   \le \frac{C'_\eta \cdot (\log x_Q)^{1+\eta}}{x_Q}. \]
  -/)
  (title := /-- Dyadic Summation Bound under Exponential Growth -/)
  (latexEnv := "lemma")]
lemma integral_weighted_pattern_exp
    (η : ℝ) (_hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℕ → ℝ) (Q R : ℕ),
      (∀ k, Real.exp 1 ≤ x k) → Monotone x →
      (∀ k, 0 ≤ y k) → (∀ k, 1 ≤ k → y k ≤ (k : ℝ) ^ η) →
      1 ≤ Q → Q < R →
      (∀ k ∈ Finset.Icc Q R, Real.exp k ≤ x k) →
      ∑ k ∈ Finset.Icc Q R, y k / x k ≤
        C * (Real.log (x Q)) ^ (1 + η) / x Q := by
  sorry_using [integral_weighted_pattern_poly]

@[blueprint "lem:local-peak"
  (statement := /--
Fix a positive integer $d$ and a tuple
$\mathbf{w} = (w_0,\dots,w_{d-1})$ of non-negative integers with
$w_{d-1} \ge 1$; set $W \coloneq \max_{0 \le j \le d-1} w_j$. Let $c > 1$ be
a real number with
\[ (c - 1) \sum_{j=0}^{d-1} w_j c^j = W c^{d-1}. \]
Let $\{a_n\}_{n=0}^\infty$ be a sequence of positive integers, set
$\mu_n \coloneq (\log a_n)/c^n$ and $\delta_n \coloneq 1/(n+1)^2$. Suppose
indices $P \le Q$ satisfy $Q \ge P + d - 2$ and
\[ (1 + \delta_Q) \mu_k < \mu_{Q+1} \quad \text{for every}\
   k \in \{P,\dots,Q\}. \]
Then
\[ \frac{(a_P a_{P+1} \cdots a_Q)^W}
        {a_{Q-d+2}^{w_0} a_{Q-d+3}^{w_1} \cdots a_{Q+1}^{w_{d-1}}}
   \le a_{Q+1}^{-1/(Q^2 + 1)}. \]
  -/)
  (proof := /--
Set $Q_0 \coloneq Q - d + 2 \ge P$. Since $c$ is a root of
$P_{\mathbf{w}}(x) = (x-1)\sum_{j=0}^{d-1} w_j x^j - W x^{d-1}$ and $c > 1$,
\[ W \sum_{k=P}^{Q} c^k \le W \sum_{k=1}^{Q} c^k
   \le \frac{W c^{Q+1}}{c-1}
   = c^{Q_0} \cdot \frac{W c^{d-1}}{c-1}
   = c^{Q_0} \sum_{j=0}^{d-1} w_j c^j. \]
Using $\log a_n = c^n \mu_n$, the logarithm of the ratio equals
\begin{align*}
  & W \sum_{k=P}^{Q} c^k \mu_k - \sum_{k=Q_0}^{Q+1} w_{k-Q_0} c^k \mu_k \\
  & = \sum_{k=P}^{Q_0 - 1} W c^k \mu_k +
      \sum_{k=Q_0}^{Q} (W - w_{k-Q_0}) c^k \mu_k -
      w_{d-1} c^{Q+1} \mu_{Q+1}.
\end{align*}
Each $W - w_{k-Q_0}$ is non-negative, and the assumption
$(1 + \delta_Q) \mu_k < \mu_{Q+1}$ for $k \in \{P,\dots,Q\}$ gives
$\mu_k < \mu_{Q+1}/(1+\delta_Q)$. Therefore
\[ \log \frac{(a_P \cdots a_Q)^W}
       {a_{Q_0}^{w_0} \cdots a_{Q+1}^{w_{d-1}}}
   \le \frac{\mu_{Q+1}}{1+\delta_Q} \Bigl(
     W \sum_{k=P}^{Q} c^k - c^{Q_0} \sum_{j=0}^{d-2} w_j c^j \Bigr)
   - w_{d-1} c^{Q+1} \mu_{Q+1}. \]
The first parenthesis is bounded by $w_{d-1} c^{Q+1}$, hence the right-hand
side is at most
$-\delta_Q \mu_{Q+1}/(1 + \delta_Q) \cdot w_{d-1} c^{Q+1}
 \le -c^{Q+1}\mu_{Q+1}/(Q^2 + 1)$.
Exponentiating and using $c^{Q+1}\mu_{Q+1} = \log a_{Q+1}$ yields the
claim.
  -/)
  (title := /-- Local-Peak Inequality (Lemma 6) -/)
  (latexEnv := "lemma")]
lemma local_peak
    (d : ℕ) (_hd : 1 ≤ d) (w : ℕ → ℕ) (_hw_last_pos : 1 ≤ w (d - 1))
    (W : ℕ) (_hW : W = (Finset.range d).sup w)
    (c : ℝ) (_hc_gt_one : 1 < c)
    (_hc_eq : (c - 1) * ∑ j ∈ Finset.range d, (w j : ℝ) * c ^ j =
              (W : ℝ) * c ^ (d - 1))
    (a : ℕ → ℕ) (_ha_pos : ∀ n, 0 < a n)
    (P Q : ℕ) (_hQ : P + d - 2 ≤ Q)
    (_h_peak : ∀ k ∈ Finset.Icc P Q,
      (1 + (1 : ℝ) / ((Q : ℝ) + 1) ^ 2) *
        (Real.log (a k) / c ^ k) <
      Real.log (a (Q + 1)) / c ^ (Q + 1)) :
    (∏ k ∈ Finset.Icc P Q, (a k : ℝ) ^ W) /
        (∏ j ∈ Finset.range d, (a (Q - d + 2 + j) : ℝ) ^ w j) ≤
      (a (Q + 1) : ℝ) ^ (-(1 : ℝ) / ((Q : ℝ) ^ 2 + 1)) := by sorry

@[blueprint "lem:prop-erdos1051"
  (statement := /--
Fix a positive integer $d$ and a tuple
$\mathbf{w} = (w_0,\dots,w_{d-1})$ of non-negative integers with
$w_{d-1} \ge 1$; set $W \coloneq \max_{0 \le j \le d-1} w_j$. Let $c > 1$ be
a real number with $(c-1)\sum_{j=0}^{d-1} w_j c^j = W c^{d-1}$. Let
$\{a_n\}_{n=0}^\infty$ and $\{b_n\}_{n=0}^\infty$ be sequences of positive
integers with $\{a_n\}$ monotonically increasing, and assume there exist
real numbers $0 < \eta < \tau$ such that
\[ b_n \le n^\eta, \quad
   \prod_{j=0}^{d-1} a_{n+j}^{w_j} \ge n^{1+\tau} \]
for every $n \ge 1$; assume further that
$\limsup_{n\to\infty} a_n^{1/c^n} = \infty$. For every $N \in \mathbb{N}$
set $D_N \coloneq \prod_{k=0}^{N-1} a_k^W$ and
$r_N \coloneq \sum_{n=N}^\infty b_n / \prod_{j=0}^{d-1} a_{n+j}^{w_j}$. Then
\[ \liminf_{N\to\infty} D_N \, r_N = 0. \]
  -/)
  (proof := /--
Set $\alpha \coloneq (\tau - \eta)/(1 + \tau) > 0$,
$M \coloneq \lceil 2/\alpha \rceil$, and
\[ A \coloneq \max \Bigl\{ MW + 1,\ \prod_{n=1}^\infty (1 + 1/n^2),\
   W \sup_{x \ge 1} x^2/c^x \Bigr\}; \]
the product converges and the supremum is finite because $c > 1$.
Set $\delta_n = 1/(n+1)^2$ and $\mu_n = (\log a_n)/c^n$, and let
$\mathcal{P}$ be the peak set furnished by
\cref{lem:borel-peak-set-infinite}, which is infinite; along $\mathcal{P}$
one has $\mu_{n+1} \to \infty$.

\textbf{Case (A)}: there are infinitely many $N$ with
$\prod_{j=0}^{d-1} a_{N+j}^{w_j} \ge D_N^M$. The hypotheses
$b_n \le n^\eta$ and $\prod_{j=0}^{d-1} a_{n+j}^{w_j} \ge n^{1+\tau}$ allow
\cref{lem:integral-weighted-pattern-poly} to apply to the tail $r_N$,
giving $r_N \ll 1/\bigl(\prod a_{N+j}^{w_j}\bigr)^\alpha$. Combining with
the case hypothesis yields
$D_N r_N \ll D_N^{1 - M\alpha} \to 0$ along this subsequence because
$M \ge 2/\alpha$ and $D_N \to \infty$.

\textbf{Case (B)}: $a_n \ge \mathrm{e}^n$ for every $n$. Then
$\prod_{j=0}^{d-1} a_{N+j}^{w_j} \ge a_N^{w_{d-1}} \ge \mathrm{e}^N$, so
\cref{lem:integral-weighted-pattern-exp} gives
$r_N \ll (\log x_{N+1})^{1+\eta}/x_{N+1}$ (with
$x_n \coloneq \prod a_{n+j-d+1}^{w_j}$). Applying \cref{lem:local-peak}
with $P = 0$ and $Q = N$ (for $N \in \mathcal{P}$) yields
$D_N / x_{N+1} \le a_{N+1}^{-1/(N^2+1)}$. Combining gives
\[ \log(D_N r_N) \le -\frac{\log a_{N+1}}{N^2+1}
   + (1 + \eta)\log\log x_{N+1} + O(1), \]
which, using $\log a_{N+1} = c^{N+1}\mu_{N+1}$ and $\log\log x_{N+1}
\ll N + \log \mu_{N+1}$, tends to $-\infty$ along $\mathcal{P}$.

\textbf{Case (C)}: neither (A) nor (B) holds, so for sufficiently large $n$
we have $\prod a_{n+j}^{w_j} < D_n^M$, and infinitely many $n$ satisfy
$a_n < \mathrm{e}^n$. Using $w_{d-1} \ge 1$ and monotonicity of
$\{a_n\}$ we deduce $a_n \le \prod a_{n+j-d+1}^{w_j} < D_n^M$, whence
$D_{n+1} = a_n^W D_n \le D_n^{MW+1}$; iteratively,
$D_{n+k} \le D_n^{A^k}$ for $k \ge 1$. Fix a large
$R \in \mathcal{P}$ with $c^{R+1} > R+1$ and $\mu_{R+1} > 1$; let $P < R$ be
the largest index with $a_P < \mathrm{e}^P$. Then $a_n \ge \mathrm{e}^n$
for every $n \in \{P+1,\ldots,R+1\}$, $D_P \le \mathrm{e}^{P^2 W}$, and
\[ \mu_{P+k} \le \frac{\log D_{P+k}}{c^{P+k}}
   \le \frac{P^2 W}{c^P} \Bigl( \frac{A}{c} \Bigr)^k \le A^{k+1} \]
for every $k \ge 1$ and every sufficiently large $P$ (by definition of
$A$). In particular, $\mu_{R+1} \le A^{R - P + 2}$ forces
$R - P \to \infty$ along $\mathcal{P}$.

Let $\mathcal{P}^\ast \coloneq \{m \in \{P+d,\ldots,R\} : \mu_{m+1} > 1
\text{ and } (1+\delta_m)\max_{P \le k \le m}\mu_k < \mu_{m+1}\}$. Then
$R \in \mathcal{P}^\ast$, and denoting by $Q$ the smallest element of
$\mathcal{P}^\ast$, the bounds $\mu_{P+k} \le A^{k+1}$ and the minimality
of $Q$ give $\max_{P \le k \le Q}\mu_k \le A^{d+2}$. Split
\[ D_Q r_Q = \Sigma_1 + \Sigma_2, \quad
   \Sigma_1 \coloneq D_Q \sum_{k=Q+1}^R \frac{b_k}{\prod a^{w}}, \quad
   \Sigma_2 \coloneq D_Q \sum_{k=R+1}^\infty \frac{b_k}{\prod a^{w}}. \]
Since $a_n \ge \mathrm{e}^n$ on $\{P+1,\ldots,R+1\}$,
\cref{lem:integral-weighted-pattern-exp} applies to $\Sigma_1$, and
combining with \cref{lem:local-peak} (valid because the $\mathcal{P}^\ast$
condition is precisely its hypothesis) gives
$\log \Sigma_1 \le -c^{Q+1}/(Q^2+1) + O(Q^2) \to -\infty$.
For $\Sigma_2$, \cref{lem:integral-weighted-pattern-poly} gives
$\sum_{k = R+1}^\infty b_k/\prod a^{w} \ll 1/x_{R+1}^\alpha$. Using
$\log D_Q \le O(c^R)$ (from the bounds on $\mu_k$) and
$\log x_{R+1} \ge \log a_{R+1} = c^{R+1}\mu_{R+1}$, we obtain
$\log \Sigma_2 \le c^{R+1}(-\alpha \mu_{R+1} + O(1)) \to -\infty$ along
$\mathcal{P}$. Consequently $D_{Q(R)} r_{Q(R)} \to 0$ along
$R \in \mathcal{P}$, giving $\liminf_N D_N r_N = 0$.
  -/)
  (title := /-- Analytic Key Proposition -/)
  (latexEnv := "lemma")]
lemma prop_erdos1051
    (d : ℕ) (_hd : 1 ≤ d)
    (w : ℕ → ℕ) (_hw_last_pos : 1 ≤ w (d - 1))
    (W : ℕ) (_hW : W = (Finset.range d).sup w)
    (c : ℝ) (_hc_gt_one : 1 < c)
    (_hc_eq : (c - 1) * ∑ j ∈ Finset.range d, (w j : ℝ) * c ^ j =
              (W : ℝ) * c ^ (d - 1))
    (a b : ℕ → ℕ) (_ha_pos : ∀ n, 0 < a n) (_hb_pos : ∀ n, 0 < b n)
    (_ha_mono : Monotone a)
    (η τ : ℝ) (_hη_pos : 0 < η) (_hητ : η < τ)
    (_hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (_ha_prod_bound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + τ) ≤
        ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ (w j : ℕ))
    (_ha_limsup : ∀ M : ℝ,
      ∃ᶠ n in Filter.atTop, M < (a n : ℝ) ^ ((c ^ n : ℝ)⁻¹)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      (∏ k ∈ Finset.range N, (a k : ℝ) ^ W) *
        (∑' n : ℕ, (b n : ℝ) /
           ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ (w j : ℕ) -
         ∑ n ∈ Finset.range N, (b n : ℝ) /
           ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ (w j : ℕ)) < ε := by
  sorry_using [borel_peak_set_infinite, integral_weighted_pattern_poly,
               integral_weighted_pattern_exp, local_peak]

@[blueprint "thm:erdos1051-gen"
  (statement := /--
Fix a positive integer $d$ and a tuple
$\mathbf{w} = (w_0,w_1,\dots,w_{d-1})$ of non-negative integers with
$w_{d-1} \ge 1$; set $W \coloneq \max_{0 \le j \le d-1} w_j$. Let $c > 1$ be
a real number with $(c-1)\sum_{j=0}^{d-1} w_j c^j = W c^{d-1}$. Let
$\{a_n\}_{n=0}^\infty$ and $\{b_n\}_{n=0}^\infty$ be sequences of positive
integers, with $\{a_n\}$ monotonically increasing. Assume there exist
$0 < \eta < \tau$ such that
\[ b_n \le n^\eta \quad\text{and}\quad
   \prod_{j=0}^{d-1} a_{n+j}^{w_j} \ge n^{1+\tau} \]
for every $n \ge 1$, and $\limsup_{n\to\infty} a_n^{1/c^n} = \infty$. Then
the infinite sum
\[ S \coloneq \sum_{n=0}^\infty
   \frac{b_n}{\prod_{j=0}^{d-1} a_{n+j}^{w_j}} \]
is irrational.
  -/)
  (proof := /--
With $D_N = \prod_{k=0}^{N-1} a_k^W$ and
$r_N = \sum_{n=N}^\infty b_n / \prod_{j=0}^{d-1} a_{n+j}^{w_j}$, the
partial sum $\sum_{n=0}^{N-1} b_n/\prod_{j=0}^{d-1} a_{n+j}^{w_j}$ has
denominator dividing $D_N$: each factor $a_{n+j}^{w_j}$ with
$n + j \le N - 1$ divides $a_{n+j}^W$, which divides $D_N$ because
$w_j \le W$. Hence the integrality hypothesis of \cref{lem:mahler-criterion} is
satisfied. The summand is strictly positive for every $n$, and by
\cref{lem:prop-erdos1051} we have $\liminf_N D_N r_N = 0$, providing the
remaining hypothesis of \cref{lem:mahler-criterion}. Applying \cref{lem:mahler-criterion}
gives the irrationality of $S$.
  -/)
  (title := /-- Generalized Irrationality Theorem (Erdős–Graham #1051) -/)
  (latexEnv := "theorem")]
theorem erdos1051_gen
    (d : ℕ) (_hd : 1 ≤ d)
    (w : ℕ → ℕ) (_hw_last_pos : 1 ≤ w (d - 1))
    (W : ℕ) (_hW : W = (Finset.range d).sup w)
    (c : ℝ) (_hc_gt_one : 1 < c)
    (_hc_eq : (c - 1) * ∑ j ∈ Finset.range d, (w j : ℝ) * c ^ j =
              (W : ℝ) * c ^ (d - 1))
    (a b : ℕ → ℕ) (_ha_pos : ∀ n, 0 < a n) (_hb_pos : ∀ n, 0 < b n)
    (_ha_mono : Monotone a)
    (η τ : ℝ) (_hη_pos : 0 < η) (_hητ : η < τ)
    (_hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (_ha_prod_bound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + τ) ≤
        ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ (w j : ℕ))
    (_ha_limsup : ∀ M : ℝ,
      ∃ᶠ n in Filter.atTop, M < (a n : ℝ) ^ ((c ^ n : ℝ)⁻¹)) :
    Irrational (∑' n : ℕ, (b n : ℝ) /
      ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ (w j : ℕ)) := by
  sorry_using [mahler_criterion, prop_erdos1051]

@[blueprint "lem:polynomial-lower-bound-uniform"
  (statement := /--
Fix a positive integer $d$ and let $\psi > 1$ be a real number satisfying
$\psi^d = \psi^{d-1} + 1$. Let $\{a_n\}_{n=0}^\infty$ be a monotonically
increasing sequence of positive integers with
$\lim_{n\to\infty} a_n^{1/\psi^n} = \infty$. Then there exist a real number
$\tau > 0$ and an integer $N_0 \ge 0$ such that
\[ n^{1 + \tau} \le \prod_{j=0}^{d-1} a_{n+j} \]
for every $n \ge N_0$.
  -/)
  (proof := /--
From $a_n^{1/\psi^n} \to \infty$ and $\psi > 1$ we obtain
$(\log a_n)/\psi^n \to \infty$, hence $\log a_n \to \infty$, and therefore
$a_n \to \infty$. Since $\{a_n\}$ is a non-decreasing sequence of positive
integers tending to infinity, for every $m \in \mathbb{N}$ there is some
$N_m$ with $a_{N_m} \ge m$, and $a_n \ge m$ for every $n \ge N_m$; choosing
$m = n$ inductively yields an $N_1$ with $a_n \ge n$ for every $n \ge N_1$.
If $d \ge 2$, then for every $n \ge N_1$,
\[ \prod_{j=0}^{d-1} a_{n+j} \ge a_n^d \ge n^d \ge n^{1 + \tau} \]
holds for any $\tau \in (0, d-1]$.
If $d = 1$, then $\psi$ satisfies $\psi = \psi^0 + 1 = 2$, so the hypothesis
$a_n^{1/2^n} \to \infty$ gives $a_n \ge 2^{2^n} \ge n^2 \ge n^{1+\tau}$ for
$\tau \in (0, 1]$ and all $n \ge N_2$ for some threshold $N_2$. Taking
$N_0 = \max\{N_1, N_2\}$ concludes the proof.
  -/)
  (title := /-- Uniform-Weight Polynomial Lower Bound -/)
  (latexEnv := "lemma")]
lemma polynomial_lower_bound_uniform
    (d : ℕ) (_hd : 1 ≤ d)
    (ψ : ℝ) (_hψ_gt_one : 1 < ψ) (_hψ_eq : ψ ^ d = ψ ^ (d - 1) + 1)
    (a : ℕ → ℕ) (_ha_pos : ∀ n, 0 < a n) (_ha_mono : Monotone a)
    (_ha_lim : Filter.Tendsto
      (fun n : ℕ => (a n : ℝ) ^ ((ψ ^ n : ℝ)⁻¹))
      Filter.atTop Filter.atTop) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      (n : ℝ) ^ (1 + τ) ≤ ∏ j ∈ Finset.range d, (a (n + j) : ℝ) := by sorry

@[blueprint "thm:erdos1051-sharp-irrat"
  (statement := /--
Fix a positive integer $d$ and let $\psi > 1$ be a real number satisfying
$\psi^d = \psi^{d-1} + 1$. If $\{a_n\}_{n=0}^\infty$ is a monotonically
increasing sequence of positive integers with
$\lim_{n\to\infty} a_n^{1/\psi^n} = \infty$, then the infinite sum
\[ \sum_{n=0}^\infty \frac{1}{a_n a_{n+1} \cdots a_{n+d-1}} \]
is irrational.
  -/)
  (proof := /--
Apply \cref{thm:erdos1051-gen} with uniform weights $w_j = 1$ for
$0 \le j \le d-1$ and constant $b_n = 1$, so that $W = 1$; with this
choice the polynomial relation
$(c-1)\sum_{j=0}^{d-1} c^j = c^{d-1}$ simplifies to $c^d = c^{d-1} + 1$,
and $c = \psi$ satisfies it by hypothesis. The limsup hypothesis holds
a fortiori from the limit hypothesis. The bound
$b_n = 1 \le n^\eta$ for any $\eta > 0$ and $n \ge 1$ is immediate.
The polynomial lower bound
$\prod_{j=0}^{d-1} a_{n+j} \ge n^{1+\tau}$ for some $\tau > 0$ and for every
$n$ beyond a threshold is furnished by
\cref{lem:polynomial-lower-bound-uniform}. Modifying finitely many initial
terms of $\{a_n\}$ does not change the irrationality of the sum, so we may
assume the bound holds for every $n \ge 1$; \cref{thm:erdos1051-gen} then
gives the irrationality of the stated sum.
  -/)
  (title := /-- Sharp Irrationality: Uniform-Weight Case (Erdős–Graham) -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_irrat
    (d : ℕ) (_hd : 1 ≤ d)
    (ψ : ℝ) (_hψ_gt_one : 1 < ψ) (_hψ_eq : ψ ^ d = ψ ^ (d - 1) + 1)
    (a : ℕ → ℕ) (_ha_pos : ∀ n, 0 < a n) (_ha_mono : Monotone a)
    (_ha_lim : Filter.Tendsto
      (fun n : ℕ => (a n : ℝ) ^ ((ψ ^ n : ℝ)⁻¹))
      Filter.atTop Filter.atTop) :
    Irrational (∑' n,
      (∏ j ∈ Finset.range d, (a (n + j) : ℝ))⁻¹) := by
  sorry_using [erdos1051_gen, polynomial_lower_bound_uniform]

@[blueprint "lem:negative-construction"
  (statement := /--
Fix a positive integer $d$ and a tuple
$\mathbf{w} = (w_0,\dots,w_{d-1})$ of non-negative integers with
$w_{d-1} \ge 1$. Let $\{\beta_n\}_{n=0}^\infty$ and
$\{\gamma_n\}_{n=0}^\infty$ be monotonically increasing sequences of
positive integers with $\beta_n \le \gamma_n$ for every $n$, and such that
the series
$\sum_{n=0}^\infty 1/(\beta_n^{w_0} \beta_{n+1}^{w_1} \cdots
\beta_{n+d-1}^{w_{d-1}})$ converges,
$\lim_{n\to\infty} \beta_n / \gamma_n = 0$, and
\[ \lim_{n\to\infty}
   \Bigl(\frac{\beta_n}{\gamma_{n+1}}\Bigr)^{w_0} \cdots
   \Bigl(\frac{\beta_{n+d-2}}{\gamma_{n+d-1}}\Bigr)^{w_{d-2}}
   \Bigl(\frac{\beta_{n+d-1}}{\beta_{n+d}}\Bigr)^{w_{d-1}} \beta_{n+d-1}
   = \infty. \]
Then there exists a sequence $\{a_n\}_{n=0}^\infty$ of positive integers
with $\beta_n \le a_n \le \gamma_n$ for every $n$ such that
\[ \sum_{n=0}^\infty
   \frac{1}{a_n^{w_0} a_{n+1}^{w_1} \cdots a_{n+d-1}^{w_{d-1}}}
   \in \mathbb{Q}. \]
  -/)
  (proof := /--
Set $J_n \coloneq [\beta_n, \gamma_n] \cap \mathbb{N}$ and, for any integer
sequence $\{a_n\}$ with $a_n \in J_n$, write
$S(a) \coloneq \sum_n 1/(a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}})$.
We prove that for all sufficiently large $N$ and all choices
$a_n \in J_n$, $0 \le n \le N+1$, with $a_{N+1} < \gamma_{N+1}$, the closed
interval
\[ \bigl[ S(a_0,\ldots,a_N,a_{N+1},\gamma_{N+2},\gamma_{N+3},\ldots),\
S(a_0,\ldots,a_N,a_{N+1},\beta_{N+2},\beta_{N+3},\ldots) \bigr] \]
and its shift with $a_{N+1}$ replaced by $a_{N+1} + 1$ have overlapping
union. This reduces, after cancelling terms whose index is either greater
than $N + 2$ or in the range $\{N-d+4,\ldots,N+1\}$ (where the required
monotonicity follows from $\beta_{n+d-1}/\gamma_{n+d-1} \to 0$), to
comparing two terms with indices $n = N - d + 2$ and $n = N - d + 3$. The
reduced inequality is equivalent to
\[ \Bigl(\frac{a_{N-d+2}}{a_{N-d+3}}\Bigr)^{w_0} \cdots
   \Bigl(\frac{a_N}{a_{N+1}}\Bigr)^{w_{d-2}}
   \Bigl(\frac{a_{N+1}}{\beta_{N+2}}\Bigr)^{w_{d-1}}
   a_{N+1} \ge R_N \]
where $R_N$ is bounded by a finite constant depending only on
$\mathbf{w}$, via the identity
$\lim_{x \to \infty} x(1 - (x/(x+1))^{w_{d-1}}) = w_{d-1}$ and the second
hypothesis. The left-hand side is bounded below by
$(\beta_{N-d+2}/\gamma_{N-d+3})^{w_0} \cdots (\beta_{N+1}/\beta_{N+2})^{w_{d-1}}
\beta_{N+1}$, which tends to infinity by the third hypothesis.

Hence, for $N$ sufficiently large, the intervals with $a_{N+1}$ ranging
over $J_{N+1}$ cover
$[S(a_0,\ldots,a_N,\gamma_{N+1},\gamma_{N+2},\ldots),
  S(a_0,\ldots,a_N,\beta_{N+1},\beta_{N+2},\ldots)]$ with overlap.
Consequently, the set of sums $S(a)$ with $a_n \in J_n$ for every $n$ is a
finite union of non-degenerate closed intervals of positive length, which
meet $\mathbb{Q}$ because $\mathbb{Q}$ is dense in $\mathbb{R}$. Select a
rational number in this set and a corresponding realization $\{a_n\}$ via
the inductive construction tracking membership in the nested intervals.
  -/)
  (title := /-- Negative-Type Construction (Non-Constructive) -/)
  (latexEnv := "lemma")]
lemma negative_construction
    (d : ℕ) (_hd : 1 ≤ d)
    (w : ℕ → ℕ) (_hw_last_pos : 1 ≤ w (d - 1))
    (β γ : ℕ → ℕ)
    (_hβ_pos : ∀ n, 0 < β n) (_hγ_pos : ∀ n, 0 < γ n)
    (_hβ_mono : Monotone β) (_hγ_mono : Monotone γ)
    (_hβγ : ∀ n, β n ≤ γ n)
    (_h_sum_finite : Summable (fun n : ℕ =>
      (∏ j ∈ Finset.range d, (β (n + j) : ℝ) ^ w j)⁻¹))
    (_h_ratio_zero : Filter.Tendsto
      (fun n : ℕ => (β n : ℝ) / (γ n : ℝ))
      Filter.atTop (nhds 0))
    (_h_divergent : Filter.Tendsto
      (fun n : ℕ =>
        (∏ j ∈ Finset.range (d - 1),
          ((β (n + j) : ℝ) / (γ (n + j + 1) : ℝ)) ^ w j) *
        (((β (n + d - 1) : ℝ) / (β (n + d) : ℝ)) ^ w (d - 1)) *
        (β (n + d - 1) : ℝ))
      Filter.atTop Filter.atTop) :
    ∃ a : ℕ → ℕ, (∀ n, β n ≤ a n) ∧ (∀ n, a n ≤ γ n) ∧
      ¬ Irrational (∑' n : ℕ,
        (∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)⁻¹) := by sorry

@[blueprint "thm:erdos1051-sharp-rat"
  (statement := /--
Fix a positive integer $d$ and let $\psi > 1$ be a real number satisfying
$\psi^d = \psi^{d-1} + 1$. For every real number $C > 1$ there exists a
strictly increasing sequence of positive integers
$\{a_n\}_{n=0}^\infty$ such that
$\lim_{n\to\infty} a_n^{1/\psi^n} = C$ and the infinite sum
$\sum_{n=0}^\infty 1/(a_n a_{n+1}\cdots a_{n+d-1})$ is a rational number.
  -/)
  (proof := /--
Specialize \cref{lem:negative-construction} to uniform weights
$w_j = 1$ for $0 \le j \le d-1$. With this choice, the polynomial
$\widetilde P_{\mathbf w}(x) = (x-1)\sum_{j=0}^{d-1} x^j - x^{d-1}
 = x^d - x^{d-1} - 1$, whose positive root is $\psi$. Define
$\beta_n \coloneq \lfloor C^{\psi^n + n^2 + 1} \rfloor$ and
$\gamma_n \coloneq \lfloor C^{\psi^n + n^2 + n} \rfloor$ for every
$n \ge 0$. Both $\{\beta_n\}$ and $\{\gamma_n\}$ are monotonically
increasing sequences of positive integers (after possibly redefining
finitely many initial terms), with $\beta_n \le \gamma_n$. The series
$\sum 1/(\beta_n \beta_{n+1}\cdots\beta_{n+d-1})$ converges by the
super-exponential growth $\beta_n \ge C^{\psi^n}$ ($\psi > 1$); the ratio
$\beta_n/\gamma_n = C^{1 - n + o(1)}$ tends to $0$.

The divergence hypothesis of \cref{lem:negative-construction}, after
substituting the explicit $\beta$ and $\gamma$ and using
$(\psi - 1)\sum_{j=0}^{d-1} \psi^j - \psi^{d-1} = 0$ (the defining
equation of $\psi$), simplifies to
$\lim_{n\to\infty} C^{n^2 + O(n)} = \infty$, which holds for $C > 1$. By
\cref{lem:negative-construction} there is a positive-integer sequence
$\{a_n\}$ with $\beta_n \le a_n \le \gamma_n$ and rational sum. From
$\beta_n \le a_n \le \gamma_n$ we deduce $a_n = C^{\psi^n + O(n^2)}$, so
$a_n^{1/\psi^n} \to C$ as $n \to \infty$.

The sequence $\{a_n\}$ so constructed is only eventually strictly
increasing, because $\gamma_n < \beta_{n+1}$ for all $n$ beyond some
threshold $n_0$ (the exponent difference
$\psi^{n+1} + (n+1)^2 + 1 - (\psi^n + n^2 + n)$ tends to infinity since
$\psi > 1$). For $n < n_0$ redefine $a_n \coloneq n + 1$; the sum
changes by a finite rational amount, hence remains rational. The resulting
sequence is strictly increasing from $n = 0$ and preserves
$a_n^{1/\psi^n} \to C$.
  -/)
  (title := /-- Sharp Rationality via Uniform-Weight Construction (Erdős–Graham Problem \#1051) -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_rat
    (d : ℕ) (_hd : 1 ≤ d)
    (ψ : ℝ) (_hψ_gt_one : 1 < ψ) (_hψ_eq : ψ ^ d = ψ ^ (d - 1) + 1)
    (C : ℝ) (_hC_gt_one : 1 < C) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      Filter.Tendsto
        (fun n : ℕ => (a n : ℝ) ^ ((ψ ^ n : ℝ)⁻¹))
        Filter.atTop (nhds C) ∧
      ¬ Irrational (∑' n : ℕ,
        (∏ j ∈ Finset.range d, (a (n + j) : ℝ))⁻¹) := by
  sorry_using [negative_construction]

-- Failure-path probe for CI diagnosis workflow.
theorem failure_probe_diag : (0 : ℕ) = 1 := rfl
