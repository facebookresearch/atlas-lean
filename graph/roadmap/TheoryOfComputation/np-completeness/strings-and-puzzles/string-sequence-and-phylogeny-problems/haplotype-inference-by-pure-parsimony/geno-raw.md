# Geno Raw

Test whether `g` consists of `decodeNat m` complete frames, each encoding a number at
most `2`. The input to the frame loop's predicate is `delimit m ++ g`.
