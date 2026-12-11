# Bounded unfolding of the call-by-value fixpoint

Let $t=\lambda x.\,\lambda y.\,y\,(\lambda z.\,x\,x\,y\,z)$ and $\theta=t\,t$, with applications associated to the left. For every value $v$ of the deterministic λ-fragment and $z$ fresh for $v$, the call-by-value fixpoint unfolds in at most two weak β-steps:

$$
\theta\,v \;\to_{\mathrm{det}}^{\le 2}\; v\,(\lambda z.\,\theta\,v\,z).
$$

The recursive call on the right is beneath an abstraction. The bound counts the unfolding, not the subsequent evaluation of the application of $v$.

## Depends on

- [Terms and weak reduction of the deterministic λ-fragment](terms-and-weak-reduction-of-the-deterministic-lambda-fragment.md)

## Proof depends on

No separate proof prerequisite.

## Sources

- Ugo Dal Lago and Simone Martini, [“On Constructor Rewrite Systems and the Lambda Calculus”](https://lmcs.episciences.org/1213/pdf), LMCS 8(3:12), 2012, Lemma 1.2 and its proof (one function: the displayed combinator, with bound $2$).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §2, “Fixpoint operator” (the two weak β-steps).
