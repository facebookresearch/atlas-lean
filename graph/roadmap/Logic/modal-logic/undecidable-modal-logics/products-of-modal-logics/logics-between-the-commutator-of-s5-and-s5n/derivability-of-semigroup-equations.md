# Derivability of semigroup equations using the associative law

Let $k \in \mathbb{N}$ and let $T_k$ be the set of terms built from the variables $v_0, \dots, v_k$ with one binary operation symbol $;$, so that $T_k$ is the least set that contains $v_0, \dots, v_k$ and contains $(u ; v)$ whenever it contains $u$ and $v$. An *equation* over $T_k$ is a pair of terms $u, v \in T_k$, written $u \approx v$. For $m \in \mathbb{N}$ and terms $p_0, \dots, p_m, q_0, \dots, q_m, r, s \in T_k$, the equation $r \approx s$ is *derivable from $p_0 \approx q_0, \dots, p_m \approx q_m$ using the associative law* when $(r, s)$ belongs to every [equivalence relation](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md) $E \subseteq T_k \times T_k$ with the following properties:

- (A0) $(p_0, q_0), \dots, (p_m, q_m) \in E$;
- (A1) $((u ; v) ; w,\ u ; (v ; w)) \in E$ for all $u, v, w \in T_k$;
- (A2) if $(u, v) \in E$ and $w \in T_k$, then $(u ; w,\ v ; w) \in E$ and $(w ; u,\ w ; v) \in E$.

## Remarks

The source's claims beyond the statement above. The page follows Maddux's definition (Maddux, pp. 311–312) and writes $T_k$ for his $T_n$, since $n$ is the dimension on the other pages of this folder.

## Depends on

- [Equivalence relation](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)

## Proof depends on

None.

## Sources

- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: pp. 311–312 (the terms $T_n$ and derivability using the associative law).
