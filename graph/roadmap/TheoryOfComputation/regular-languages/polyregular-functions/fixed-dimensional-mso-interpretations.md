# Fixed-dimensional MSO interpretations of relational structures

Fix an integer $k\geq 1$ and input and output relational vocabularies $\sigma$ and $\tau$. A $k$-dimensional MSO interpretation specifies a universe formula $U$ with $k$ free variables and, for each $r$-ary relation name $R$ in $\tau$, a formula $\varphi_R$ with $kr$ free variables. All are MSO formulas over $\sigma$. Their free variables range over elements, even when the formulas quantify over sets.

On a $\sigma$-structure $A$, an output element is a tuple in

$$
D_A=\{\bar x\in A^k : A\models U(\bar x)\}.
$$

For $\bar x_1,\ldots,\bar x_r\in D_A$, the output relation $R$ holds exactly when $A\models\varphi_R(\bar x_1,\ldots,\bar x_r)$, with the input tuples concatenated in that order. A first-order interpretation has the same semantics but uses only first-order formulas.

## Depends on

- [Monadic second-order logic on relational structures](mso-on-relational-structures.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, [*String-to-String Interpretations With Polynomial-Size Output*](https://doi.org/10.4230/LIPIcs.ICALP.2019.106), ICALP 2019, §2.1, Definition 1 and the semantics immediately following it, p. 106:3.
