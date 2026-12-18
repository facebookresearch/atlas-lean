# Finite-control simulation with fixed coins and short oracle queries

Fix positive integers $N,q,t$, a nonnegative integer $\ell$, and an oracle $O\subseteq\{0,1\}^*$. Let $M$ be a $q$-state randomized machine with an initially blank two-way read/write work tape over a finite alphabet $\Gamma$ with a distinguished blank symbol, a one-way read-only input tape, and a one-way read-only random tape. Its additional oracle tape is used as a query buffer: the machine appends bits to a binary word, may clear the word, and can test its membership in $O$ in one step. The buffer starts empty and holds at most $\ell$ bits. Assume that $M$ outputs a bit within $t$ steps on every $N$-bit input and every $t$-bit coin string, reading at most one fresh random bit per step. For each fixed $r\in\{0,1\}^t$, there is a deterministic machine with only the input and work tapes, using the same work-tape alphabet $\Gamma$ and blank symbol, with at most $q(2^{\ell+1}-1)(t+1)$ states and running time at most $t$ on length-$N$ inputs. Its output on every such input $x$ equals the output of $M$ with oracle $O$ and random tape $r$. The deterministic transition table may depend on $N$, $M$, $O$, and $r$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, and Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS (2021), doi:10.4230/LIPIcs.STACS.2021.23, Section 3.2, Lemma 22, p. 23:13.
