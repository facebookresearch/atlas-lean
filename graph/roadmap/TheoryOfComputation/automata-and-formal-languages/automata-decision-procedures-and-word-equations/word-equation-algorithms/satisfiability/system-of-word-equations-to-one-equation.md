# Systems of word equations over at least two letters reduce to one equation

Over an alphabet with at least two letters, every finite system of word equations has exactly the same solutions as one word equation, built from the system in polynomial time.

Over a finite alphabet with distinct letters `a` and `b`, every finite system
has exactly the same solutions as `WordEq.combineSystem a b es`, including substitutions
with empty images. Its sides are respectively
`L₁ a ⋯ Lₖ a R₁ ⋯ Rₖ L₁ b ⋯ Lₖ b` and
`R₁ a ⋯ Rₖ a L₁ ⋯ Lₖ R₁ b ⋯ Rₖ b`; the empty system gives `ε = ε`.

The construction is polynomial-time computable by a finite multi-stack Turing
machine under `encodeSystem` and `encodeEquation`. For this computational clause,
variables have binary natural-number names; every finite system over an arbitrary
variable set can be represented by naming its finitely many occurring variables.
Alphabet letters are tokens in the fixed finite alphabet `Fin 6 ⊕ A`.

## Expansion

If $\sigma$ solves every $L_i = R_i$, the two sides have the same image. Conversely, let $\sigma$ solve the single equation and write $\ell_i = \sigma(L_i)$, $r_i = \sigma(R_i)$. The images of the two sides have lengths $2\sum_i |\ell_i| + \sum_i |r_i| + 2k$ and $2 \sum_i |r_i| + \sum_i |\ell_i| + 2k$, so $\sum_i |\ell_i| = \sum_i |r_i|$. Then the prefixes $\ell_1 a \cdots \ell_k a$ and $r_1 a \cdots r_k a$ of the two images have the same length and are equal, and so are the suffixes $\ell_1 b \cdots \ell_k b$ and $r_1 b \cdots r_k b$. If $|\ell_1| < |r_1|$, the first equality makes $\ell_1 a$ a prefix of $r_1$ and the second makes $\ell_1 b$ a prefix of $r_1$, impossible as $a \neq b$; by symmetry $|\ell_1| = |r_1|$, hence $\ell_1 = r_1$. Cancelling and repeating gives $\ell_i = r_i$ for all $i$. This is the elementary fact the source names: $ua$ and $ub$ prefixes of $va$ and $vb$ with $a \neq b$ force $u = v$.

## See also

- The two sides of the single equation have $3 \sum_i (|L_i| + |R_i|) + 4k$ symbols together: `WordEq.combineSystem_symbols`, about [the combined equation](../part-01/combine-system.md).
- In the token-record model, with one unit of input size for each record as well as each symbol, the counted construction takes at most $10\,(1 + \sum_i (|L_i| + |R_i|) + k)$ steps: `WordEq.combineSystemCounted_steps_le`, about [the counted construction](../part-01/combine-system-counted.md).

## Sources

- Volker Diekert, "Makanin's Algorithm for Solving Word Equations with Regular Constraints", Report Nr. 1998/02, Fakultät Informatik, Universität Stuttgart (1998), https://elib.uni-stuttgart.de/server/api/core/bitstreams/3846bd76-7ca9-4e0d-8595-75cc76db3018/content; with minor modifications Chapter 12, "Makanin's Algorithm", of M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press (2002), 387–442, https://doi.org/10.1017/CBO9781107326019.013, Proposition 2.9 (Section 2.4, "From a system to a single equation and vice versa"); the proof is left as Problem 2.2
- Aleksi Saarela, "Hardness Results for Constant-Free Pattern Languages and Word Equations", ICALP 2020, LIPIcs 168, Article 140 (2020), https://doi.org/10.4230/LIPIcs.ICALP.2020.140, Section 2 (after the definitions of the satisfiability problems), which records that with at least two constant letters a finite system has a single equation with the same solutions, constructible in polynomial time
