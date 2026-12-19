# Minimum excluded natural number

For a finite set $U$ of natural numbers, return the least natural number not in $U$.
This is the kernel-computable counterpart of `MetaMathlibExt.maximumNimMex`; `mex_eq_maximumNimMex`
shows that the two agree.

## Sources

- Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), January 14, 2011, §2 (mex in the definition of nim-value); the bounded minimum implementation is used here.
