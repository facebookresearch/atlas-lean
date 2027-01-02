# Monotonicity of reflexive transitive closure

Let $R$ and $P$ be binary relations on the same set $X$. Write $R^*$ and $P^*$ for their [reflexive transitive closures](definition-of-reflexive-transitive-closure.md), which allow finite chains of steps, including zero steps. If $x\,R\,y$ implies $x\,P\,y$ for every $x,y\in X$, then

$$
R^*\subseteq P^*.
$$

## Sources

- Mathlib, [`Relation.ReflTransGen.mono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Relation.lean#L744-L745).
