# Expectations under a change of measure of finite relative entropy

Let `μ` and `ν` be
probability measures on `α` with `KL(μ ‖ ν) < ∞`, and let `f : α → ℝ` be measurable and
sub-Gaussian under `ν` with variance proxy `c ≥ 0`: for every real `t`, the moment generating
function `∫ exp(t (f - ∫ f dν)) dν` is finite and at most `exp(c t² / 2)`. Then `f` is
`μ`-integrable and
`|∫ f dμ - ∫ f dν| ≤ √(2 c KL(μ ‖ ν))`,
the relative entropy taken in nats.

## Sources

- A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of learning algorithms*, NeurIPS 30 (2017), the proof of Lemma 1 in Appendix A (p. 11) of arXiv:1705.07809v2, the version read, which is written there for the joint law of a pair of random variables and the product of its marginals. Derived here: the statement for two arbitrary probability measures, and the integrability of `f` under `μ`.
