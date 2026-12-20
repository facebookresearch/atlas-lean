# Revealing a crossover bit except for erasures costs only the unrevealed noise entropy

Let the input be a bit with one-probability $p$, the independent crossover probability $d$,
and the independent probability of hiding the noise bit $e$, all in $[0,1]$. The receiver
observes the flipped bit as well as the crossover bit when revealed. Put $q=(1-p)d+p(1-d)$.
In bits the mutual information is $[(1-e)h(p)+e(h(q)-h(d))]/\log 2$, with binary entropy
$h$ in nats. Its maximum over input laws is $1-e h(d)/\log 2$, attained by a fair input.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part IV, Exercise IV.35(a), p. 471, asks for the ordinary capacity with interior crossover and erasure probabilities. The six-output joint law, all-input formula and one-use information maximum including endpoints are proved here; no feedback is assumed. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
