module

public import E32.Main
public import E32.MainMore

/-!
# Solution: monogamy of the squared negativity for three parties (OQM E32)

The theorem `E32.negativityMonogamy` of `Challenge.lean` is proved in `E32/Main.lean`, and the
nineteen theorems of version 2, `E32.MainMore.constantEquality` to `E32.MainMore.strictMonogamy`,
are proved in `E32/MainMore.lean`, from the definitions of `E32/Defs.lean`, which are those of
`Challenge.lean`. Comparator checks that the statements and the definitions they use agree, and
that the proofs use no axioms other than `propext`, `Quot.sound` and `Classical.choice`.
-/
