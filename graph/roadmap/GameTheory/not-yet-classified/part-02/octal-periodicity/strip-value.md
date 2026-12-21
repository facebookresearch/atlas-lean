# Normal-play strip value

In the finite octal rule with digits `digit` and removal
cutoff $k$, the value of one strip is the least nonnegative integer missing among option
values. Removing counters leaves zero, one, or two nonempty strips as permitted by the digit;
their values are combined by bitwise exclusive-or, with zero for a missing strip. The last
player able to move wins.

## Sources

- A. N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616), arXiv v2 (21 December 2006), Lectures 1–2, Sprague–Grundy evaluation and Theorem 2.4.
