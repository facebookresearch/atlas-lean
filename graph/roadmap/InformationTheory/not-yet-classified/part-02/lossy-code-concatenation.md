# Concatenating lossy block codes gives a limit for their optimal fixed-budget rate

Let a memoryless source have a probability law on a finite nonempty alphabet. The reconstruction
alphabet can be arbitrary, and single-symbol distortion is nonnegative. For a real budget $D$,
assume
there is a feasible reconstruction at every length. A reconstruction of an $n$-symbol word is
feasible if its expected sum of coordinate distortions is at most $nD$. Let $M_n$ be the least
number of distinct output words among feasible deterministic reconstructions. Feasibility
forces $D\ge0$ and $M_n>0$. Then
$M_{a+b}\le M_aM_b$ and $(\log M_n)/n$ converges to its infimum over $n\ge1$. Rates use nats.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part V, Exercise V.2, (V.1), p. 545, asks for subadditivity of the log code size and its limiting per-symbol infimum under separable distortion. The finite-source form with an arbitrary reconstruction alphabet, image sizes, explicit feasibility and the zero-length case is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
