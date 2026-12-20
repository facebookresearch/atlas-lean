# Integer two-counter machines with sign tests

A program has finitely many locations $\ell_1,\ldots,\ell_n$ and two counters
$c_1,c_2$ taking values in $\mathbb Z$. Execution starts at $\ell_1$ with both
counters zero. Each location carries one instruction:

- Increment or decrement one counter by one, leave the other unchanged, and
  advance to the next location. Such an instruction at $\ell_i$ requires $i<n$,
  so its successor $\ell_{i+1}$ is a program location. Decrement is allowed at zero.
- Test one counter $c_i$ without changing either counter: go to location
  $\ell$ if $c_i\ge 0$, and to location $\ell'$ if $c_i<0$.
- Halt.

The machine halts when its execution reaches a halt instruction; the final
counter values are unrestricted.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Alur and M. Raghothaman, [“Decision problems for additive regular functions”](https://doi.org/10.1007/978-3-642-39212-2_7), *ICALP 2013*, Part II, pp. 37–48, §5.2. The [full version, arXiv:1304.7029v1](https://arxiv.org/abs/1304.7029v1), §5.2, p. 27, specifies the machine immediately before Definition 14.
