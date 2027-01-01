# Remainder of a remainder, negative residue case

Let $a$, $A$, $B$ and $C$ be integers with
$C \ge 2$ such that $C$ divides $A$, $a < 0$, and $B \equiv a \pmod C$. With Euclidean integer
quotient $A / B$ and remainder $A \bmod B$ (equal to $\lfloor A/B \rfloor$ and the remainder in
$\{0, 1, \dots, B - 1\}$ when $B > 0$, and under the totalized convention $A / 0 = 0$,
$A \bmod 0 = A$ when $B = 0$), if $|a| \cdot ((A / B) \bmod C) < C$, then
$(A \bmod B) \bmod C = |a| \cdot ((A / B) \bmod C)$.

## Sources

- M. Prunescu and J. M. Shunia, *On Modular Representations of C-Recursive Integer Sequences*, Journal of Integer Sequences 28 (2025), Article 25.5.3, Lemma 7(i), for $A > 0$, $B > 0$, and $B \nmid A$; the extension to arbitrary integers $A$ and $B$ is derived here.
