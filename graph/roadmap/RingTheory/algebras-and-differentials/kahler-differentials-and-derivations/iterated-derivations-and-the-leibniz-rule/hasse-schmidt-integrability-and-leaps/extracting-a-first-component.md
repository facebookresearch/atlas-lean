# Integrating an early component with control of the final operator

Let $A$ be a commutative algebra over a commutative ring of prime characteristic $p$, and let $I\subseteq A$. Assume that $I$ is an ideal and that for some $a\geq1$ the logarithmically integrable first-component modules agree at $M-1$ and $M$ for every $1<M<p^a$ which is not a power of $p$. Fix integers $e\geq1$ and $1\leq s\leq a$. Suppose $D$ has length $ep^s$, satisfies $D_i=0$ for $1\leq i<e$, and preserves $I$ through degree $ep^s-1$. There exists a length-$p^s$ integral $E$ of $D_e$, preserving $I$ through degree $p^s-1$, such that

$$\left(E_{p^s}-D_{ep^s}\right)(I)\subseteq I.$$

Neither top component is assumed to preserve $I$.

## Remarks

The source's claims beyond the statement above. The source states its Theorem 3.14 for every integer $p\ge2$ and every commutative base ring, under the [no-leap condition](nonpower-logarithmic-integrability.md) $H^I_{p,a}$. To remove a component in degree $m$, its proof uses two facts on exponents. Let $p\ge2$, $s\ge1$, $e\ge1$ and $m$ be integers with $e\le m<ep^s$. There is a largest integer $r\ge0$ with $mp^r<ep^s$, and $r<s$ (Definition 3.1 and Lemma 3.2). If $e$ does not divide $m$, then $mp^{r+1}-1\ge ep^s$ (Lemma 3.3).

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Logarithmic subgroups and integrable first-component submodules](integrable-submodules.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [The no-leap condition at nonpower lengths below a bound](nonpower-logarithmic-integrability.md), for the assumption on the modules

## Proof depends on

- [Series maps and the group law for higher derivations](composition.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md), for truncations
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)
- [Logarithmic integrals of higher derivations](logarithmic-integrals.md)
- [Logarithmic subgroups and integrable first-component submodules](integrable-submodules.md), for the subgroup of logarithmic sequences
- [Right composition by a logarithmic sequence preserves the final obstruction](composition-preserves-top-obstruction.md)
- [A component outside an additively closed set of indices is a derivation](component-outside-an-additive-set-is-a-derivation.md)
- [A logarithmic integral spaced to start at a given index](spaced-logarithmic-corrections.md)
- [A sequence supported on the multiples of an integer is a spaced sequence](sequences-supported-on-multiples.md)

## Expansion

Induct on $s$, for all $e$ at once, and put $N=ep^s$. For $e=1$ take $E=D$. For $e>1$ clear the components of $D$ at the indices not divisible by $e$, one block $je<m<(j+1)e$ after the other, for $j=1,\dots,p^s-1$. When block $j$ is reached, all components at earlier positive indices not divisible by $e$ are zero. One block takes the following steps, as in the source's proof of its Theorem 3.14 (Lemmas 3.12, 3.13 and 3.15–3.18).

1. **A temporary copy.** Truncate $D$ at $N-1$. All components of the copy preserve $I$. Let $m$ be its first positive index with a nonzero component, and let $\delta$ be that component. It is a [derivation](component-outside-an-additive-set-is-a-derivation.md).
2. **Integrating $\delta$.** Let $r\ge0$ be the largest integer with $mp^r<N$; then $r<s$. For $r=0$ the sequence $(\mathrm{id},\delta)$ is an integral of length $1$. For $r\ge1$ truncate at $mp^r$ and apply the statement with $m$ and $r$ in place of $e$ and $s$. The integral of $\delta$ found in this way preserves $I$ in degree $p^r$ too, because the component at $mp^r<N$ does. So $\delta$ is $I$-logarithmically integrable to length $p^r$, and by the equalities at nonpower lengths also to length $p^{r+1}-1$. This last step may change the integral, and it does not reach length $p^{r+1}$. For $s=1$ only $r=0$ occurs, so the induction needs no separate first case; the source treats $s=1$ apart, in its Lemmas 3.10 and 3.11.
3. **The correction.** By the choice of $r$, $N-1\le mp^{r+1}-1$, and if $e\nmid m$ then even $N\le mp^{r+1}-1$, as in the Remarks. So there is an $I$-logarithmic sequence [supported on the multiples of $m$](spaced-logarithmic-corrections.md) with component $-\delta$ at $m$, of length $N-1$ in every case and of length $N$ if $e\nmid m$. Composing with it on the right cancels $\delta$ and leaves the components below $m$ as they are.
4. **The multiples of $e$, on the copy only.** Cancel the components of the copy at $e,2e,\dots,je$ in this way and in this order. The corrections are supported on multiples of $e$. They do not change block $j$, because every additional term contains a component of the copy at an earlier positive index not divisible by $e$, which is zero.
5. **The block.** The copy now has no nonzero component at the indices $1,\dots,je$. Take the nonzero components in the block in increasing order. Each has a correction of full length $N$, and cancelling it in the copy does not change the others in the block. Then compose $D$ itself on the right with these corrections of length $N$, and with no others. Within the block each of them changes only the component at its own index $m$, because $2m>(j+1)e$ and the components of $D$ at $1,\dots,e-1$ are zero. So the block of $D$ is cleared, and the components up to $je$, among them $D_e$, stay the same. The component at $N$ changes by [a map that preserves $I$](composition-preserves-top-obstruction.md).

After the last block, $D$ has become a sequence $D'$ supported on the multiples of $e$, with $D'_e=D_e$ and $(D'_N-D_N)(I)\subseteq I$. The maps $E_i=D'_{ei}$ for $0\le i\le p^s$ [form the required integral](sequences-supported-on-multiples.md).

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §3.2, Hypothesis 3.7, p. 16, and Theorem 3.14, pp. 18–20, in its prime-characteristic application; the theorem itself is conditional on that hypothesis. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
- The proof given with this page, by induction on $s$, is derived here.
