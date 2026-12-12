# Exponent of periodicity bound for context equations

In a size-minimal solution of a context equation, a single unary letter is repeated in a row at most exponentially often in the size of the equation.

Let $\Sigma$ be a finite ranked signature, $u = v$ a [context equation](equation.md) over $\Sigma$ and $S$ a [size-minimal solution](is-size-minimal.md) of it. Write $|u|$ for the number of nodes of the term $u$, and for a unary letter $a \in \Sigma$ and $m \ge 0$ let $a^m$ be the [ground context](ground-context.md) $a(a(\cdots a(\Omega) \cdots))$ with $m$ letters $a$, so that $a^0 = \Omega$. There is a constant $c > 0$, independent of $\Sigma$, of the equation and of $S$, such that the following holds. If for a context variable $X$ the value $S(X)$ is a composition $t\, a^m\, t'$ of ground contexts $t$, $a^m$, $t'$, or if for a first-order variable $x$ the value $S(x)$ is $t\, a^m\, t'$ with $t$ a ground context and $t'$ a ground term (compositions as in [composition of terms with holes](plug.md)), then

$$
m \le 2^{\,c\,(|u| + |v|)} .
$$

## Depends on

- [Context equations](equation.md)
- [Size-minimal solutions](is-size-minimal.md)
- [Ground contexts](ground-context.md)
- [Composition of terms with holes](plug.md)

## Proof depends on

None.

## Informally uses

- [Exponential bound on the exponent of periodicity](../minimal-solutions/exponential-bound-on-exponent-of-periodicity.md): the source says that for a unary letter the proof is essentially the same as for word equations, where the bound is this page's analogue.

## Remarks

The source's claims beyond the statement above. Jeż (arXiv:1310.4367v2, Section 3.2): "Lemma 5 (Exponent of periodicity bound [31]). Let S be a size-minimal solution of a context equation u = v." Jeż (same section, after Lemma 5): "We use Lemma 5 only for the case when s is a unary letter". Jeż (Section 6.1.2, proof of Lemma 15): "Without loss of generality we can focus on size-minimal solutions". Jeż states Lemma 5 for an arbitrary ground context $s$ in place of the unary letter, with the bound written $m = 2^{O(|u|+|v|)}$.

The statements of the same bound in other sources, which the page does not rest on. The abstract of the reference [31] says: "if a context unification problem of size d is unifiable, then there is also a unifier with an exponent of periodicity smaller than" $O(2^{1.07 d})$ (Schmidt-Schauß and Schulz, RTA 1998, abstract), which promises the bound for some unifier. Vorobyov (*Theoretical Computer Science* 275 (2002), 463–479, Introduction, pp. 466–467) describes that paper as showing "that whenever a context equation has a solution, it has a solution of bounded exponent of periodicity, computable from the size of equation." Levy, Schmidt-Schauß and Villaret (IJCAR 2006, LNAI 4130, Section 2, Lemma 2.2) state, for stratified context unification problems only, that "There exists a constant α ∈ R such that, for every SCU-problem E, every size-minimal solution σ", the exponent is at most $2^{\alpha |E|}$; there a solution is size-minimal when it minimises the sum of the sizes $|\sigma(Z)|$ over the free variables, and the lemma is credited to Schmidt-Schauß, *Journal of Logic and Computation* 12(6) (2002).

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Lemma 5 (Section 3.2, "Properties of solutions"). The statement is Jeż's, in a refereed paper; he does not prove it, and attributes it to Schmidt-Schauß and Schulz, "On the exponent of periodicity of minimal solutions of context equations", RTA 1998, LNCS 1379, 61–75, https://doi.org/10.1007/BFb0052361. The page states the case of a unary letter, which Jeż says is the one he uses.
- Not verified: the 1998 paper was not read first-hand, only its abstract. So the page does not check that paper's definitions of size and of exponent of periodicity, whether its bound covers every size-minimal solution or only some unifier, nor whether its constant depends on the signature; the page takes these from Jeż's statement of Lemma 5.
