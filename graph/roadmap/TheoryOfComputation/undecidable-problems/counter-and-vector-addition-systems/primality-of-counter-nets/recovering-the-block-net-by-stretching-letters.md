# Recovering the block net by stretching letters

Let $\mathcal C$ be the reduction net for one-counter nets $\mathcal A,\mathcal B$ on $\Sigma$, with separator $\triangleright$ and block net $\mathcal P$ on $\Lambda=\{a,b,c,\#\}$. Suppose $u\in L(\mathcal A)\setminus L(\mathcal B)$. Let $D$ be the largest final counter of an accepting run of $\mathcal A$ on $u$. For any integer $k>D$, let $h_k$ replace $a,b,c$ by $a^k,b^k,c^k$, respectively, and leave $\#$ unchanged, extending by concatenation. Then

$$
\{w\in\Lambda^*:u\triangleright h_k(w)\in L(\mathcal C)\}=L(\mathcal P).
$$

The stretch factor depends on the fixed witness and not on $w$.

## Depends on

- [Counter nets](counter-nets.md)
- [The reduction net of two one-counter nets](reduction-net-of-two-one-counter-nets.md)
- [The block net $\mathcal P$](prime-two-counter-net.md)
- [Inverse image under a word morphism](../../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/inverse-homomorphic-images-of-regular-languages/word-morphism-preimage.md)

## Proof depends on

- A fixed input word has finitely many runs from the initial states with counter zero, so a nonempty set of final credits of accepting runs on that word has a maximum.
- For integers $s,t$ and $0\le e<k$, the inequality $ks+e\ge kt$ holds exactly when $s\ge t$.

## Expansion

Check the separator effect against the source. Track the credit carried from the prefix into the first counter. Check the word shape before comparing the two payment inequalities, including empty blocks and missing payment letters.

## Sources

- Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun, *Dimension-Minimality and Primality of Counter Nets*, DOI 10.1007/978-3-031-57231-9_11, for the reduction and the block net. The stretch identity is derived here.
