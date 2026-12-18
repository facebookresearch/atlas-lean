# Unique costs supporting an observed interior survival curve

Take positive prizes and
nonnegative discounts on the played dates and a nonnegative terminal value. Start survival at one
and suppose it stays positive and strictly decreases through the last date. Let
$h_i=1-\sqrt{s_{i+1}/s_i}$ for $i\lt n$. The concession probability must be $h_i$, the live
value must be $h_iv_i/2$, and the cost paid on mutual continuation must equal the discounted
next live value plus $h_iv_i/[2(1-h_i)]$. At the final transition use the given terminal
value instead. These formulas attain the observations and are unique on the played dates.
All recovered costs are positive. Survival concerns both firms remaining, not one firm's refusal
alone.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, §6.4.1, p. 130, discounts future payoffs. The inverse survival and equilibrium cost calculations are proved here.
