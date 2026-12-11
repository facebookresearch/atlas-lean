# Cell

`cell X Y i j = diagonalEndpointFrom X Y (i - j) (j - i) (min i j)` (natural subtraction):
the positive reflected endpoint for prefixes of lengths `i` and `j`. The first increment
has indices `(i - j, j - i)` and the last, when both prefixes are nonempty, `(i - 1, j - 1)`.
The negative endpoint is `cell (-X) Y i j`.
