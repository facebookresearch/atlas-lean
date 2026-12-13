# Reachability by a run of cost exactly zero

Fix a priced timed automaton, an initial configuration $(q,\nu)$ (a location
and a valuation of its clocks), and a target location $q'$. The target is
reachable at cost exactly zero if there exists a finite run from $(q,\nu)$
ending at $q'$ whose cost is zero. The run alternates delays and switches;
its cost is the sum of the prices of its individual delays and edges. The
condition concerns the cost of an actual run, not the infimum over runs.

## Depends on

- [Priced timed automata with nonlinear prices](priced-timed-automata-with-nonlinear-prices.md)

## Proof depends on

None.

## Sources

- D. Bhave, S. N. Krishna and A. Trivedi, [“On Nonlinear Prices in Timed Automata”](https://doi.org/10.4204/EPTCS.232.9), *EPTCS* 232 (2016), 65–78, §2, pp. 67–68 (run cost and optimal cost); §3, pp. 69–70 (the exact-zero run condition and initial counter encoding).
