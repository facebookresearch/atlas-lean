# The tangent normalization for a common Heegner point

Take the [local height data](neron-symbol-as-a-heegner-intersection.md) with $N>1$, $m\ge1$ prime to $N$,
$c=(x)-(\infty)$, $d=(x)-(0)$ and $v\mid p$, but now suppose $r_{\mathcal A}(m)\ne0$. The divisors $c$ and
$T_m d^\sigma$ have $x$ in common. Let $u=\#(\mathcal O_K^\times/\{\pm1\})$.

Use a local parameter $g$ at $x$ normalized as follows. With $z$ in the upper half-plane, $q=e^{2\pi i z}$
and $\eta$ the Dedekind eta function, the leading term of $\omega=\eta(z)^4\,dq/q$ at $x$ is
$g^{1/u}\,dg/g$. Take the tangent vector $\partial$ with $dg(\partial)=1$.
The symbol at $v$ is defined using $c_y=(y)-(\infty)$ by

$$
\langle c,T_m d^\sigma\rangle_v=
\lim_{y\to x}\left(\langle c_y,T_m d^\sigma\rangle_v-r_{\mathcal A}(m)\log|g(y)|_v\right),
$$

where $y$ avoids the support of $T_m d^\sigma$. For the section $\underline x$ over $W$, put
$(\underline x\cdot\underline x)=\operatorname{ord}_v(\alpha)$, where $\alpha\partial$ is a basis of the
relative tangent module of the model along $\underline x$ over $W$ and $\operatorname{ord}_v(\pi)=1$.
With this convention the intersection formula still holds:

$$
\langle c,T_m d^\sigma\rangle_v=-(\underline x\cdot T_m\underline x^\sigma)\log q_v.
$$

## Expansion

Separate the change-of-parameter rule in II (5.2) from the tangent calculation III (8.1). For the evaluation
of the diagonal, isolate the extra automorphisms modulo $\pi^n$ in III (8.2) and the change of cusp component
at $v\mid N$ in III (8.6). For $v\nmid mN$, the target in III (8.4) is the [intersection sum](heegner-intersection-as-a-homomorphism-sum.md)
with only the degree-$m$ maps modulo $\pi^n$ that do not come from maps over $W$. For $v\mid m$ the count
of quasi-canonical lifts in (8.5) supplies further terms. The proof of (8.2) on p. 263 omits the argument at
primes dividing $2$ or $3$; that step needs a separate proof.

## Depends on

- [Néron's local symbol as an intersection of Heegner sections](neron-symbol-as-a-heegner-intersection.md), for the disjoint symbol, $W$, $\pi$ and $q_v$
- [Multiplicity of a Heegner point in a Hecke divisor](multiplicity-in-a-hecke-divisor.md), for the coefficient at $x$
- [Theta series of an ideal class](../../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md), for $u$ and $r_{\mathcal A}$
- [Dedekind eta function](../../../modular-forms-q-series/modular-forms/dedekind-eta-function-and-eta-products/exp-log-eta.md), for $\eta$

## Proof depends on

The local limit and the dependence on the tangent vector are the inputs in II (5.1)–(5.3). III §8 applies
the self-intersection convention to (0.2).

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320:
  II §5, (5.1)–(5.4) and the normalization after (5.4), pp. 249–250; III (0.2), p. 252; III §8,
  (8.1) and the sentence following it, Lemma (8.2) and its proof, pp. 262–263, and (8.4)–(8.6), p. 264.
