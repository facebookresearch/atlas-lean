# Håstad's switching lemma for fixed-size restrictions

Let $F$ be a CNF or DNF on $n$
variables of width at most $k\ge1$. Given $0\lt p<1/5$ with $pn$ integral, keep exactly $pn$
uniformly chosen variables free and independently assign a fair bit to each other variable.
For each integer $t\ge1$, with probability strictly greater than $1-(10pk)^t$, the restricted
function has both a width-at-most-$t$ CNF and a width-at-most-$t$ DNF on the free variables.

## Sources

- R. Williams, *CS294-152: Lower Bounds*, MIT (2018), [lecture notes on the AC0 switching lemma](https://people.csail.mit.edu/rrw/cs294-2018/ac0-switching-lemma.txt), the sections on shrinking depth (the switching lemma) and on its proof (the positive-width convention).
