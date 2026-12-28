# A odd is square holds

With $m = 8$, let $a(0) = -1$, $a(1) = 4$, $a(2) = -13 + 6(m-1) + 3(m-1)^2 = 176$,
$a(3) = (m^2-8)^2 = 3136$ and
$a(n) = m^4 a(n-4) + (2m)^2 a(n-3) - 4a(n-1) = 4096\,a(n-4) + 256\,a(n-3) - 4a(n-1)$ ($n \ge 4$).
Then $a(2n+1)$ is a perfect square for every $n \ge 0$.

## Remarks

The source's claims beyond the statement above. The entry's first comment states the conjecture for every member of the family, of which this sequence is the case $m = 8$, and its second comment, by Ralf Stephan (25 May 2026), reports a proof of the case $m = 8$ by an AI agent (OEIS A113254, revision 32, 17 August 2026) (not read; unverified).

## Sources

- OEIS A113254, https://oeis.org/A113254, which defines the sequence as the case $m = 8$ of a family of recurrences and records the conjecture that $a(2n+1)$ is a perfect square for every member of the family (see A113249).
