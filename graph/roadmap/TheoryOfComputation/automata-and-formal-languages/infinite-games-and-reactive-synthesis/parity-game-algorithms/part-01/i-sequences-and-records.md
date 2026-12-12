# i-sequences and records

Let $\mathcal{G}$ be a [parity game](../../parity-games/parity-game.md) with $n$ positions, whose priorities are positive integers, and consider a finite or infinite play
$v_1 v_2 \cdots$. An *$i$-sequence for Eve* in it is a sequence of $2^i$ positions $a_1, \dots, a_{2^i}$ visited in this order (at increasing times, not
necessarily consecutive) such that for every $k < 2^i$ the largest priority of the positions visited from the visit of $a_k$ to the visit of $a_{k+1}$, both
included, is even.

Let $\ell$ be the least natural number such that $2^\ell>2n$. Eve's record has slots $b_0,\ldots,b_\ell$, each either a positive priority or the empty marker $0$, which has neither parity. All slots are empty before the first visit. Process each visit, including the first. If $b_\ell\ne0$, leave the record unchanged. Otherwise, for the visited priority $b$, choose the largest $i$ satisfying either (a) $b_i$ is empty or odd, $b$ is even, and every lower slot holds a positive even priority; or (b) $0<b_i<b$. If there is no such $i$, leave the record unchanged. Otherwise set $b_i=b$, clear every lower slot and keep every higher slot unchanged.

After any number of visits read, Eve is declared the winner exactly when $b_\ell\ne0$. For Adam, exchange even and odd in both the $i$-sequence condition and the record rules.

## Sources

- C. S. Calude, S. Jain, B. Khoussainov, W. Li and F. Stephan, "Deciding parity games in quasipolynomial time", *Proceedings of the 49th ACM STOC*, 2017 (numbering of the authors' preprint, <http://www.cmap.polytechnique.fr/~gaubert/COURSM2/PARITYGAMES/paritygame.pdf>): Section 2, the definition of $i$-sequences, the winning statistics, the update rules (a) and (b), the termination condition ($b_i \ne 0$ with $2^i > 2n$) and the worked example.
