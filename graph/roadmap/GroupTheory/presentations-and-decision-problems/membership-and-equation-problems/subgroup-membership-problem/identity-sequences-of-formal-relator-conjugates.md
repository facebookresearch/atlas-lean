# Identity sequences of formal relator conjugates

Fix a group presentation $\langle X\mid R\rangle$ with relator words $r\in R$ on the
letters $X^{\pm1}$. A formal conjugate records a triple $A=(w,r,e)$, where $w$ is a word
on the same letters and $e\in\{1,-1\}$. Its associated word is

$$
c(A)=wr^e w^{-1}.
$$

Here inversion of a word reverses the letters and inverts each letter. The triple retains
the chosen conjugating word, relator and sign, not just the element represented by $c(A)$.

An **identity sequence** is a finite list $(A_1,\ldots,A_m)$ of these triples such that
$c(A_1)\cdots c(A_m)$ represents the identity in the free group $F(X)$, before imposing the
relations $R$. The empty list is allowed.

## Depends on

- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Free group](../../../free-groups/free-group.md)

## Proof depends on

None. This is a definition.

## Expansion

Check §1.2 for the data retained in a term and the use of free equality in the product test.

## Sources

- G. Baumslag, M. R. Bridson, C. F. Miller III and H. Short, *Fibre products, non-positive curvature, and decision problems*, Comment. Math. Helv. 75 (2000), §1.2, p. 460, DOI 10.1007/s000140050136.
