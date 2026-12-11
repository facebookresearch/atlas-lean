# Computing the energy-shell counts of two-level sites

Fix a natural number $N$. There are $N$ labeled sites with occupancies $0$ or $1$, site energies $0$ and $\epsilon>0$, and additive total energy. The following integer algorithm returns an array $a[0],\ldots,a[N]$ whose entry $a[r]$ counts configurations of energy $r\epsilon$.

Initialize $a[0]=1$ and set $a[r]=0$ for $1\le r\le N$. For each $m=0,\ldots,N-1$, update $a[r]\leftarrow a[r]+a[r-1]$ for $r=m+1,m,\ldots,1$, **in descending order**. Leave $a[0]$ unchanged. Each round reads only old entries: for every array $a$ and every $m<N$, the round leaves $a[0]$ and every $a[r]$ with $r>m+1$ unchanged and sets $a[r]$ to the old $a[r]+a[r-1]$ for $1\le r\le m+1$. After $m$ sites the array entry at $0\le r\le N$ counts the length-$m$ binary strings with exactly $r$ ones; it is zero for $r>m$. In particular the output is $a[r]=\binom Nr$, including the single empty configuration when $N=0$. A configuration with $k$ excited sites has energy $k\epsilon$, and for every natural number $r$, including $r>N$, the configurations of energy $r\epsilon$ are exactly as many as the length-$N$ binary strings with exactly $r$ ones.

## Why the update uses the old row

Represent a microstate of $m$ sites as a function from $\{1,\ldots,m\}$ to $\{0,1\}$. Appending zero to a string leaves its number of ones unchanged; appending one increases it by one. Deleting the last bit inverts these two constructions, and their images are disjoint. Thus for $1\le r\le m+1$ the new count at $r$ is the sum of the two *old* counts at $r$ and $r-1$. At $r=0$ there is just the all-zero string; no negative array index is needed. The empty string establishes the initial row. The excited positions identify each final string with an $r$-element subset, giving the binomial coefficient.

In the inner loop, just before updating $r$, entries at indices $r+1,\ldots,m+1$ already have their new values, while entries at $0,\ldots,r$ still have their old values. This is why updating $r$ does not count the new site twice. Entries above $m+1$ stay zero. The algorithm uses $N+1$ integer cells and exactly $N(N+1)/2$ additions to array entries, not $2^N$ visits to individual configurations. These counts concern arithmetic operations, not bit complexity.

For $N=3$ the successive active rows are $(1)$, $(1,1)$, $(1,2,1)$ and $(1,3,3,1)$. An ascending update would already give $(1,2,2)$ at $m+1=2$, assigning two states to the doubly excited shell instead of one. The positivity of $\epsilon$ ensures that distinct excitation counts describe distinct physical energy levels; the recurrence itself only counts occupations.

## Expansion

Statement prerequisites:

- [Two-level system](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/two-level-energy.md)

Proof prerequisites:

- [Fixed-size subsets with a prescribed overlap](../../Combinatorics/elementary-enumeration/fibre-and-double-counting/card-filter-powerset-card-inter-eq-choos.md): with empty distinguished set and zero overlap, this counts the possible excited subsets.

## Sources

- David Tong, *Statistical Physics*, [§1.2.3, “An Example: The Two State System”](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS2.SSS3), for the site model, total energy and choice of excited positions.
- The [binomial recursion in natural numbers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L63-L69) supplies the closed-form recurrence; the loop invariant additionally explains which array cells may be overwritten.
- NIST Digital Library of Mathematical Functions, [§26.3(iii), equation (26.3.5)](https://dlmf.nist.gov/26.3.E5), for the recurrence. The descending array update above implements it using one row; the loop invariant establishes that it reads the two old summands.
