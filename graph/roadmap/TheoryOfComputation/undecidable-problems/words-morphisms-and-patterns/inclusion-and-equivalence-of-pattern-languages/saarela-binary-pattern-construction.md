# Saarela's binary pattern construction

The construction in §3 of Saarela's paper starts with two binary patterns $U,V$ that may contain terminals. Formula (1) gives two terminal-free patterns $U',V'$ using a morphism that fixes the old variables and replaces the two letters by fresh variables $a,b$. The construction adds other variables and repeated factors; replacing the two letters alone is not the construction.

## Expansion

Separate the two verification steps for (1): preservation of inclusion under non-erasing substitutions (Lemma 9), and preservation of a failure of inclusion (Lemma 10). In Lemma 9, if a non-erasing morphism $h$ does not map $a,b$ to distinct single letters, $h(a^2b^2)$ is either $0000$, $1111$, or a binary word of length at least six. The internal-square fact in Example 5 gives the factorization $h(a^2b^2)=P Q^2 R$ with $P,Q,R$ nonempty used in that case.

The variable count in Theorem 11 uses a different step. Let the variable alphabets of $U,V$ have sizes $m,n$, respectively. Renaming the variables in one input makes one alphabet a subset of the other without changing its language. Their union has size $\max\{m,n\}$; formula (1) adds six fresh variables to that union for $U'$ and eight to the second alphabet for $V'$. The two output alphabet sizes are thus $\max\{m,n\}+6$ and $n+8$.

## Depends on

- [Pattern](pattern.md)
- [Non-erasing pattern language](non-erasing-language.md)

## Proof depends on

- [Internal squares in binary words](internal-squares-in-binary-words.md)
- [Renaming variables in binary non-erasing patterns](binary-pattern-variable-renaming.md)

## Sources

- Aleksi Saarela, [“Hardness Results for Constant-Free Pattern Languages and Word Equations”](https://doi.org/10.4230/LIPIcs.ICALP.2020.140), ICALP 2020, §2, Example 5, and §3, Example 8, construction (1), Lemmas 9–10 and the variable count in the proof of Theorem 11.
