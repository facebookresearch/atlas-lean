# When the two anchor automata accept the same language

Let $A$ be a nondeterministic nominal automaton over the equality atoms, with orbit-finite alphabet $\Sigma$. Let
$A_{\mathrm{anc}}$ and $A_{\top}$ be its [two anchor automata](anchor-construction.md) over the extended
alphabet $\Gamma$. Write $L(B)$ for the language accepted by $B$. Then

$$
L(A_{\mathrm{anc}})=L(A_{\top})\quad\Longleftrightarrow\quad L(A)=\Sigma^*.
$$

## Proof

On words over the original alphabet the languages satisfy

$$
L(A_{\mathrm{anc}})\cap\Sigma^*=L(A),\qquad L(A_{\top})\cap\Sigma^*=\Sigma^*.
$$

Thus equality on $\Gamma^*$ implies universality of $A$. Conversely, if $A$ is universal, the two
automata agree on $\Sigma^*$. On the rest of $\Gamma^*$ the proof compares the states selected by
the anchor letters: corresponding original states have identical continuation languages in the two
automata, as do corresponding copies $s_q$. Thus the two languages agree on the extended alphabet.

## Depends on

- [The anchor construction for nominal automata](anchor-construction.md)
- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)

## Proof depends on

The restrictions to the original alphabet and the comparison at the shared states use the transitions of the construction.

## Sources

- Joshua Moerman and Matteo Sammartino, [“Residuality and learning for nondeterministic nominal automata”](https://arxiv.org/pdf/1910.11666v7#page=16), *Logical Methods in Computer Science* 18(1):29 (2022), Construction 5.2, observations (1)–(3), and proof of Proposition 5.3, pp. 29:16–17.
