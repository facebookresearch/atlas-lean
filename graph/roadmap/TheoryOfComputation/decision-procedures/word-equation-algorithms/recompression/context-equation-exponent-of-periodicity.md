# Exponent of periodicity bound for context equations

A solvable context equation has a solution in which a single unary letter is repeated in a row at most exponentially often in the size of the equation.

Let $\Sigma$ be a finite ranked signature and $u = v$ a [context equation](equation.md) over $\Sigma$ that has a [solution](is-solution.md). Write $|u|$ for the number of nodes of the term $u$, and for a unary letter $a \in \Sigma$ and $m \ge 0$ let $a^m$ be the [ground context](ground-context.md) $a(a(\cdots a(\Omega) \cdots))$ with $m$ letters $a$, so that $a^0 = \Omega$. There is a constant $c > 0$, independent of $\Sigma$ and of the equation, such that $u = v$ has a solution $S$ with the following property. If for a context variable $X$ the value $S(X)$ is a composition $t\, a^m\, t'$ of ground contexts $t$, $a^m$, $t'$, or if for a first-order variable $x$ the value $S(x)$ is $t\, a^m\, t'$ with $t$ a ground context and $t'$ a ground term (compositions as in [composition of terms with holes](plug.md)), then

$$
m \le 2^{\,c\,(|u| + |v|)} .
$$

The page states the bound as the source's reference promises it, for some solution. The source states it for every [size-minimal solution](is-size-minimal.md), as quoted below, but the text of the reference could not be read, so that stronger form is not settled here.

## Remarks

The source's claims beyond the statement above. Jeż (arXiv:1310.4367v2, Section 3.2): "Lemma 5 (Exponent of periodicity bound [31]). Let S be a size-minimal solution of a context equation u = v." Jeż (same section, after Lemma 5): "We use Lemma 5 only for the case when s is a unary letter". Jeż (Section 6.1.2, proof of Lemma 15): "Without loss of generality we can focus on size-minimal solutions".

## Depends on

- [Context equations](equation.md)
- [Solutions of a context equation](is-solution.md)
- [Ground contexts](ground-context.md)
- [Composition of terms with holes](plug.md)

## Proof depends on

None.

## Sources

- Manfred Schmidt-Schauß and Klaus U. Schulz, "On the exponent of periodicity of minimal solutions of context equations", RTA 1998, LNCS 1379, 61–75 (1998), https://doi.org/10.1007/BFb0052361, abstract: "It is shown, that if a context unification problem of size d is unifiable, then there is also a unifier with an exponent of periodicity smaller than O(2^{1.07d})." Only the abstract could be read, so the definitions of size and of exponent of periodicity in the paper, whether the unifier can be taken size-minimal, and whether the constant depends on the signature are not checked; the page reads the size as $|u| + |v|$ and a chain $a^m$ as a power $s^m$ with $s = a(\Omega)$
- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Lemma 5 (Section 3.2, "Properties of solutions"), which proves nothing here: it states $m = 2^{O(|u|+|v|)}$ for an arbitrary ground context in place of $a$ and quotes it from the paper above; the page states the case of a unary letter, which Jeż says is the one it uses
