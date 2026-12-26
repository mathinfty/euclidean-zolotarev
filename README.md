# The second Zolotarev distance between two-point laws

**Zhijun Yin** · December 2026

[Lean proof](lean/EuclideanRange.lean) · [Verification log](audit/verify.log)

Let $E$ be a real Hilbert space. For centered laws $\mu,\nu$ of finite support, let $\zeta_2$ be the supremum of $|\int f\,d\mu-\int f\,d\nu|$ over differentiable real functions on $E$ whose gradient is $1$-Lipschitz.

## A closed formula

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

## Proof guide

The transport problem uses all nonnegative two-by-two matrices with the required margins. The test-function problem uses the full gradient condition on the ambient space. For the upper estimate, an auxiliary coupling produces a third variable with conditional means equal to the two original variables. A squared positive part of an affine functional, corrected by a quadratic term, attains the bound. A scalar equation determines the transition between the two branches.

| Step | Lean proof |
| --- | --- |
| Sharp Taylor estimate and converse | [`test_iff_taylor`](lean/EuclideanRange.lean#L106) |
| Admissibility of the test function | [`hinge_admissible`](lean/EuclideanRange.lean#L167) |
| Minimum transport cost | [`transport`](lean/EuclideanRange.lean#L272) |
| Upper bound and an attaining function | [`upper`](lean/EuclideanRange.lean#L378), [`sharp`](lean/EuclideanRange.lean#L494) |
| Scalar reduction | [`stationarity`](lean/EuclideanRange.lean#L572) |
| Orthogonal and positive inner products | [`orthogonal`](lean/EuclideanRange.lean#L633), [`binary_formula`](lean/EuclideanRange.lean#L641) |

The one-dimensional support problem is treated separately in [The range of the second Zolotarev distance and minimum support sizes](https://github.com/mathinfty/zolotarev-range).

## Verification

Run on Linux with Git, Elan and Python 3.10 or later.

```sh
(cd lean && lake exe cache get)
python3 verify.py --jobs 2
sha256sum -c SHA256SUMS
```

The [verification script](verify.py) checks the dependency revisions and compiles the theorem file in a temporary directory. It [replays](check/Replay.lean) all its declarations in a fresh environment with the same Lean 4.24.0 kernel. The transitive axiom check allows only `propext`, `Classical.choice` and `Quot.sound`.
