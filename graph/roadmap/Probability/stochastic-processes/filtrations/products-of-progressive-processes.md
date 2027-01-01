# Products of progressive processes

Let $(\Omega,\mathcal A)$ and $(I,\mathcal I)$ be measurable spaces, with a preorder on $I$.
Let $(\mathcal F_i)_{i\in I}$ be an increasing family of sub-$\sigma$-algebras of $\mathcal A$.
Let $E$ be a measurable space with a jointly measurable multiplication $E\times E\to E$.

A process $u:I\times\Omega\to E$ is progressive for this filtration if, for each $i\in I$,
its restriction to $I_{\le i}\times\Omega$ is measurable for the product of the trace of
$\mathcal I$ on $I_{\le i}=\{j\in I:j\le i\}$ and $\mathcal F_i$.

If $u$ and $v$ are progressive for the same filtration, then so is their pointwise product
$(i,\omega)\mapsto u(i,\omega)v(i,\omega)$.

## Sources

- Mathlib, [progressive measurability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Adapted.lean#L190-L192 "MeasureTheory.IsProgressive") and [products of progressive processes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Adapted.lean#L222-L224 "MeasureTheory.IsProgressive.mul").
