# Cheapest deposits for a required mass of deliveries

Give observed spot prices
nonnegative weights and require a positive covered mass at most their total. For every
pair of observed endpoints $a≤b$ covering that mass, form deposits $\max(0,K-a)$ and
$\max(0,b-K)$. The minimum financing bill is the least weighted cost of these pairs,
where each party's financing price is strictly positive. Every minimizing pair of
deposits, even one chosen from arbitrary nonnegative reals, is obtained from such
endpoints. This also covers spot prices all on one side of the strike and repeated prices.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Definition 4.3.4, p. 83, tests deviations. The observed-price window characterization and least collateral bill are proved here.
