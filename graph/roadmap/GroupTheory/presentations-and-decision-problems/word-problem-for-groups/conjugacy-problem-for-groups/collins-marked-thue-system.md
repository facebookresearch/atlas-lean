# Collins’s marked Thue system

A finite Thue system $\mathcal T$ consists of a finite alphabet $S$ and a finite list of pairs $(P_i,Q_i)$ of words on $S$, indexed by $1\le i\le N$ with $N\ge 0$. Words are finite strings, including the empty string, and juxtaposition denotes concatenation. Write $u=_{\mathcal T}v$ if a finite sequence of replacements takes $u$ to $v$, each replacing one side of a listed pair by the other in an arbitrary left and right context. For a symbol $q\notin S$, the marked system $\mathcal T_q$ has alphabet $S\cup\{q\}$ and relation pairs $(P_iq,qQ_i)$ for $1\le i\le N$ and $(sq,qs)$ for $s\in S$. A word of $\mathcal T_q$ is special if it contains exactly one occurrence of $q$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Donald J. Collins, "Representation of Turing reducibility by word and conjugacy problems in finitely presented groups", Acta Mathematica 128 (1972), 73–90, doi:10.1007/BF02392160, § 0, construction preceding Lemma 0.1, p. 75.
