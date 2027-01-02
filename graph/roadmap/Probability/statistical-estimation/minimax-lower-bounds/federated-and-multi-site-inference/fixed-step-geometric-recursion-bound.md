# Fixed-step bound for a geometrically weighted recursion

Let $(d_r)_{r\ge0}$ be a sequence of nonnegative real numbers. Fix $\mu>0$, $c\ge0$ and a constant step $\eta$ with $0<\mu\eta<1$. For an integer $R\ge 1/(2\mu\eta)$ put

$$
q=1-\mu\eta,\qquad w_r=q^{1-r}\quad(1\le r\le R+1),\qquad W_R=\sum_{r=1}^{R+1} w_r.
$$

Then the following upper bound holds:

$$
\begin{aligned}
\frac{1}{W_R}\sum_{r=1}^{R+1}w_r
\left(\frac{q d_{r-1}-d_r}{\eta}+c\eta\right)
&\le 3\mu d_0 q^R+c\eta\\
&\le 3\mu d_0\exp(-\mu\eta R)+c\eta.
\end{aligned}
$$

## Depends on

- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the real exponential.

## Proof depends on

- [Telescoping a sum of backward differences](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/telescoping-backward-differences.md): the weighted differences in the numerator.
- [Finite geometric sum multiplied by one minus the ratio](../../../../Algebra/big-operators/finite-geometric-sums/finite-geometric-sum-times-one-minus-the-ratio.md): the normalizing sum has $R+1$ terms.
- [Linear lower bound for the exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)
- [Addition law for the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): the natural multiple identity on real arguments (`Real.exp_nat_mul`) for the $R$th power of $\exp(-\mu\eta)$.
- [Reciprocal of the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/reciprocal-of-the-complex-exponential.md): the real identity (`Real.exp_neg`) for the reciprocal of $\exp(\mu\eta R)$.

## Sources

- Mathlib, [`Real.exp_nat_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L229-L230) and [`Real.exp_neg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L236-L237), for the two real exponential identities.

- S. P. Karimireddy et al., [*SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, ICML 2020 supplement](https://proceedings.mlr.press/v119/karimireddy20a/karimireddy20a-supp.pdf#page=14), Appendix B.2, proof of Lemma 1, PDF pp. 14–15. The weights and telescoping estimate are on p. 14. The two inequalities are the fixed-step display on p. 15 before the step is tuned.
