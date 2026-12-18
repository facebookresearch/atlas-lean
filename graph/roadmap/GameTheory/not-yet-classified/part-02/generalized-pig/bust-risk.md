# Bust probability under uninterrupted rolling

For a generalized Pig die with $n$ positive-score faces and deficit $g\ge 0$, this is the
probability of a bust before the accumulated score reaches or exceeds $g$ if the player never
banks. It is zero at $g=0$. At deficit $k+1$ the bust face contributes its probability $p_0$;
scoring face $j+1$ contributes its probability times the bust probability at deficit
$\max(0,k-j)$.

## Sources

- Crocce and Mordecki, [author PDF](https://www.cmat.edu.uy/~mordecki/articles/48.pdf), *Journal of Dynamics and Games* 5(4), October 2018, §3.2, Proposition 1(c) and its probability recursion, pp. 336–337. Success includes overshooting the target.
