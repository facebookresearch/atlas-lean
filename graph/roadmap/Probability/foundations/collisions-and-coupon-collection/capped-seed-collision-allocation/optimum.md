# Inverse-collision allocation clipped at seed caps uniquely minimizes joint collisions

Assume finite seed and output alphabets, positive row collision masses, and nonnegative
seed caps with total at least one. A nonnegative level exists at which the clipped inverse
row collision weights have total one. Every competing seed law within the caps exceeds
the optimum by at least its squared allocation error weighted by row collision masses;
equality of joint collision probabilities forces equality of the seed laws.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.1, Theorem 6.18 and seed-output collision analysis, pp. 179–181. Vadhan studies collision probability with uniform independent hash seeds. The optimal capped allocation and quantitative uniqueness are proved here.
