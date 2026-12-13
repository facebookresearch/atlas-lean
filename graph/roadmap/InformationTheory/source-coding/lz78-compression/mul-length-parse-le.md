# Distinct-parsing inequality for the LZ78 parse

Let $A$ be a finite alphabet with
$k \ge 2$ letters (hypothesis `hA`) and let $x$ be a word over $A$ of length $n$ whose LZ78 parse
has $c$ phrases. Then for every $m$,

$$m c \le n + 2 k^m.$$

The phrases other than the last are pairwise distinct and nonempty; the last one, which may
repeat an earlier phrase, is paid for by the unused empty word.
