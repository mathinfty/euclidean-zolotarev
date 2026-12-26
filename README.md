# The range of the second Zolotarev distance in Euclidean space

**Zhijun Yin** · December 2026

[Paper](papers/euclidean-range.pdf) · [LaTeX](papers/euclidean-range.tex) · [BibTeX](papers/references.bib) · [Lean proof](lean/EuclideanRange.lean) · [Verification log](audit/verify.log)

Let $E$ be a finite-dimensional real inner product space. For centered laws $\mu,\nu$ with finite second moments, let $\zeta_2$ be the supremum of $|\int f\,d\mu-\int f\,d\nu|$ over differentiable real functions on $E$ whose gradient is $1$-Lipschitz.

**Main result.** In dimension at least two, prescribe both second moments $V,U$ and the squared Wasserstein distance $W_2^2=V+U-2h$. These data are feasible exactly when $V,U\ge0$ and $0\le h\le\sqrt{VU}$. The range of $\zeta_2$ over all centered Borel probability measures is then exactly the closed interval $[L,B]$ given below. Every value occurs even when the first law is prescribed and supported on at most two points. The partner can also be supported on at most two points.

At $h=0$ the interval reduces to $\{(V+U)/2\}$. At $h=\sqrt{VU}$ it reduces to $\{|V-U|/2\}$. The two expressions agree if either variance is zero, when the law on that side must be concentrated at the origin.

**A sharp remainder.** If only the variance sum $S=V+U>0$ and the cost $w=W_2^2$ are fixed, then in every dimension

$$
\frac{w}{4}+\frac{w^2}{4(2S-w)}
\ \le\ \zeta_2(\mu,\nu)\ \le\ \frac{\sqrt{w(2S-w)}}{2}.
$$

For every $0\le w\le S$, the entire interval is realized in the plane at $V=U=S/2$. Thus the additive remainder in the lower bound is optimal for these two data.

## A closed formula for two-point laws

Write two centered two-point laws as

$$
\mu=\frac{a\delta_{-u}+\delta_{au}}{1+a},\qquad
\nu=\frac{\delta_{-bv}+b\delta_v}{1+b}.
$$

Choose the labels so that $a,b>0$, $h=\langle u,v\rangle\ge 0$ and $K=ab\ge 1$. Each centered two-point law admits this parametrization. Reversing the labels of one law changes the sign of the inner product for nonorthogonal directions. Reversing both replaces $K$ by its reciprocal and preserves the sign.

Set $V=a\lVert u\rVert^2$, $U=b\lVert v\rVert^2$ and $S=V+U$. The quadratic Wasserstein cost is $W_2^2=S-2h$. For $0<2h<S$ the exact answer is

$$
\zeta_2(\mu,\nu)=
\begin{cases}
K(S-2h)/(K-1)-S/2 & \text{if } S\le (K+1)h,\\[4pt]
\sqrt{S^2-4Kh^2}/2 & \text{if } S>(K+1)h.
\end{cases}
$$

For $h=0$ the distance is $S/2$. The nonzero-cost formula includes $K=1$, which always falls in the second branch.

## Range for a fixed first law in the interior case

Suppose $E$ is Euclidean of dimension at least two and $0<h<\sqrt{VU}$. Fix any centered two-point first law of second moment $V$. Prescribe $U$ and $W_2^2=S-2h$ for the pair. As the two-point partner varies, the range of $\zeta_2$ is precisely the closed interval $[L,B]$, where

$$
L=\begin{cases}
(V+U-2h)VU/(VU-h^2)-S/2 & \text{if } h<\min(V,U),\\[4pt]
|V-U|/2 & \text{otherwise},
\end{cases}
\qquad B=\frac{\sqrt{S^2-4h^2}}{2}.
$$

Among two-point pairs, every value has a unique normalized parameter $K$ in $[1,VU/h^2]$. The upper endpoint occurs at $K=1$, when the two ordered mass vectors agree. The lower endpoint occurs at $K=VU/h^2$, when the two supporting lines coincide. This uniqueness concerns $K$. The direction of the second line can vary.

For instance, take $V=U=W_2^2=1$ and the uniform law on $\{(-1,0),(1,0)\}$. A uniform partner on the opposite points $\pm(1/2,\sqrt{3}/2)$ attains $B=\sqrt{3}/2$. A collinear partner with masses $1/5$ and $4/5$ at $(-2,0)$ and $(1/2,0)$ attains $L=1/3$. The example in Section 4 of the paper gives a two-point partner for $\zeta_2=3/4$, which needs six support points in total on the line.

## Proof guide

For two-point laws the transport problem uses all nonnegative two-by-two matrices with the required margins. The test-function problem uses the full gradient condition on the ambient space. For the upper estimate, an auxiliary coupling produces a third variable with conditional means equal to the two original variables. A squared positive part of an affine functional, corrected by a quadratic term, attains the bound. A scalar equation determines the transition between the two branches.

| Step | Lean proof |
| --- | --- |
| Sharp Taylor estimate and converse | [`test_iff_taylor`](lean/EuclideanRange.lean#L117) |
| Admissibility of the test function | [`hinge_admissible`](lean/EuclideanRange.lean#L178) |
| Minimum transport cost | [`transport`](lean/EuclideanRange.lean#L283) |
| Upper bound and an attaining function | [`upper`](lean/EuclideanRange.lean#L389), [`sharp`](lean/EuclideanRange.lean#L505) |
| Scalar reduction | [`stationarity`](lean/EuclideanRange.lean#L583) |
| Orthogonal and positive inner products | [`orthogonal`](lean/EuclideanRange.lean#L644), [`binary_formula`](lean/EuclideanRange.lean#L652) |
| Continuity and strict monotonicity | [`value_continuous`](lean/EuclideanRange.lean#L692), [`value_strict`](lean/EuclideanRange.lean#L718) |
| Range for a fixed first law | [`fixed_binary_range`](lean/EuclideanRange.lean#L947) |
| Equality at either endpoint | [`endpoint_upper`](lean/EuclideanRange.lean#L961), [`endpoint_lower`](lean/EuclideanRange.lean#L966) |
| Uniqueness of the normalized parameter | [`unique_parameter`](lean/EuclideanRange.lean#L971) |

The one-dimensional support problem is treated separately in [The range of the second Zolotarev distance and minimum support sizes](https://github.com/mathinfty/zolotarev-range).

## General laws and verification scope

In finite dimensions, $V$ and $U$ are the traces of the two covariance matrices. The proof uses a scaled midpoint estimate for the upper bound and a quadratic envelope of a convex function for the lower bound. It then realizes every intermediate value and both endpoints by atomic measures.

The [squared Wasserstein cost](lean/EuclideanRange.lean#L2080) is the infimum of the integral of the squared distance over all [probability measures on the product](lean/EuclideanRange.lean#L2072) with the two specified marginals. The file proves that this infimum is attained and equals the [dual value](lean/EuclideanRange.lean#L1228). It then states the range theorem with the coupling definition.

The proof of quadratic Kantorovich duality for this setting uses the Riesz extension theorem on a cone of compactly supported continuous functions with an extra real coordinate. Riesz–Markov–Kakutani representation gives a measure. A cutoff argument recovers the two marginals and the transport cost. For the classical theorem see [Villani, *Optimal Transport: Old and New*, Theorem 5.10(i)](https://doi.org/10.1007/978-3-540-71050-9).

| Step | Lean proof |
| --- | --- |
| Construction of a smooth test | [`separation`](lean/EuclideanRange.lean#L1097) |
| Upper and lower bounds | [`universal_upper`](lean/EuclideanRange.lean#L1452), [`universal_lower`](lean/EuclideanRange.lean#L1514) |
| Equality of the atomic primal and dual costs | [`primal_dual`](lean/EuclideanRange.lean#L1708) |
| Construction of a two-point partner | [`realize_atoms`](lean/EuclideanRange.lean#L1747) |
| Range with fixed first law, dual formulation | [`prescribed_first`](lean/EuclideanRange.lean#L1771) |
| Range over all centered laws, dual formulation | [`full_range`](lean/EuclideanRange.lean#L1782) |
| Positive linear functional and cutoff estimate | [`extend`](lean/EuclideanRange.lean#L1884), [`bound`](lean/EuclideanRange.lean#L2010) |
| Marginals and weak duality | [`marginals`](lean/EuclideanRange.lean#L2117), [`dual_le`](lean/EuclideanRange.lean#L2167) |
| Existence and value of the minimum | [`minimum`](lean/EuclideanRange.lean#L2202), [`wasserstein_eq`](lean/EuclideanRange.lean#L2222) |
| Interior range, coupling formulation | [`coupling_range`](lean/EuclideanRange.lean#L2234) |
| Prescribed law and construction in the interior | [`coupling_prescribed`](lean/EuclideanRange.lean#L2245), [`coupling_atoms`](lean/EuclideanRange.lean#L2259) |
| Boundary values | [`zero`](lean/EuclideanRange.lean#L2303), [`maximal`](lean/EuclideanRange.lean#L2292) |
| All feasible triples and the full interval | [`feasible_iff`](lean/EuclideanRange.lean#L2421), [`closed_range`](lean/EuclideanRange.lean#L2408) |
| Fixed first law, including degenerate cases | [`closed_prescribed`](lean/EuclideanRange.lean#L2394), [`closed_atoms`](lean/EuclideanRange.lean#L2377) |
| Sharp remainder and range at fixed variance sum | [`remainder`](lean/EuclideanRange.lean#L2448), [`sum_range`](lean/EuclideanRange.lean#L2483) |

## Verification

Run on Linux with Git, Elan and Python 3.10 or later.

```sh
(cd lean && lake exe cache get)
python3 verify.py --jobs 2
sha256sum -c SHA256SUMS
```

The [verification script](verify.py) checks the dependency revisions and compiles the theorem file in a temporary directory. It [replays](check/Replay.lean) all its declarations in a fresh environment with the same Lean 4.24.0 kernel. The transitive axiom check allows only `propext`, `Classical.choice` and `Quot.sound`.
