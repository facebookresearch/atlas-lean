# Patient-level gradient sensitivity of logistic survival loss

Fix the period basis vectors $A_1,\ldots,A_q$ in the per-patient logistic survival loss. For any two admissible records $d,d'$ and any coefficient vector $f$, the gradients with respect to $f$ obey the Euclidean bound

$$
\bigl\|\nabla_f\ell(f;d)-\nabla_f\ell(f;d')\bigr\|_2\le B,\qquad B=\sum_{s=1}^q\sqrt{\|A_s\|_2^2+4}+\max_{1\le s\le q}\sqrt{4\|A_s\|_2^2+4}.
$$

Thus, for an average of $n\ge 1$ patient losses with a fixed quadratic regularizer $\Lambda\|f\|_2^2/2$, $\Lambda>0$, replacing one record changes the objective gradient by at most $B/n$ at the same coefficient vector.

## Depends on

- [Per-patient logistic loss for discrete-time survival](discrete-time-survival-logistic-loss.md)

## Proof depends on

None.

## Sources

- T. T. Nguyên and S. C. Hui, "Differentially Private Regression for Discrete-Time Survival Analysis", Proceedings of the ACM Conference on Information and Knowledge Management (CIKM 2017), doi:10.1145/3132847.3132928, arXiv:1708.07436v2, Section 4.1.2, Lemma 4.2 and the gradient estimate in the proof of Lemma 4.3, manuscript pp. 8–9.
