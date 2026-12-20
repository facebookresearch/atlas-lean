# The oracle with one truth-table position hidden

Let $O(i,y)$ be the masked set-cover oracle, where $i$ is a row encoding and $y$ is a truth-table address. For a fixed address $a$, the alternate oracle $O'_a$ has the same inputs as $O$ and is given by

$$
O'_a(i,y)=\begin{cases}0,&y=a,\\ O(i,y),&y\ne a.\end{cases}
$$

It therefore returns zero at $a$ for every choice of the row bits.

## Depends on

- [The masked truth-table oracle of a set system](set-cover-oracle.md)

## Proof depends on

None.

## Sources

- Rahul Ilango, [“Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]”](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, proof of Claim 3.3, p. 34:15 (the alternate oracle).
