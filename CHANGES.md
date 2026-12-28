* Hackage: <http://hackage.haskell.org/package/sbv>
* GitHub:  <http://github.com/LeventErkok/sbv>

### Version 14.10, Not yet released

  * [BACKWARDS COMPATIBILITY]

      - SBV keeps the transcript file open for the solver session and flushes
        each entry. GHC can reject attempts to reopen the file from the same
        process during a query. Use `queryDebug` to add comments and read the
        file after the session ends. When `verbose` is enabled, `redirectVerbose`
        and `transcript` must name different files.

      - Concurrent `sat` and `prove` calls using SBV's `WithAll` and `WithAny`
        variants now write one transcript per session. When a path is repeated,
        the first session in input order keeps it. Later sessions get numbered
        names such as `run_2.smt2` and `run_3.smt2`, skipping paths requested
        by other sessions in the same call. `WithAny` waits for cancelled
        sessions with transcripts to finish so you can read their files
        immediately on return. A slow solver shutdown can delay the result.
        For nested or independently launched calls, choose distinct transcript
        paths yourself.

      - Safety and termination checks now follow the left-to-right evaluation
        order of `.&&`, `.||` and `.=>`. A false antecedent skips the consequent.
        For symbolic `p`, `unliteral (p .&& sFalse)` now returns `Nothing` where
        it previously returned `Just False`. SBV must evaluate `p` to discover
        any assertions or recursive calls it contains. If `p` returns, the
        conjunction is always false.

      - `safe` and generated C now check a shared `sAssert` on every path that
        uses it. Previously the first use could hide a violation on another path.

      - Removed `Data.SBV.Tools.CodeGen.Legacy`. Use `Data.SBV.Tools.CodeGen` for C
        generation and `Data.SBV.Internals` for `compileToC'` and `compileToCLib'`.

      - Removed CVC4 support. Use `cvc5` instead of `cvc4`.

      - Removed the `Forte` test vector format from `Data.SBV.Tools.GenTest`.
        Use `getTestValues` for custom formats.

      - `getValue`, `getModel`, `getFunction`, `getObservables` and `getAssignment` require
        an explicit satisfiability check. Recheck after adding constraints, declarations
        or definitions, or calling `push`, `pop` or `resetAssertions`.

      - `getValue` rejects terms that would change the solver state, even on Z3.
        Before checking, use `registerType` for new sorts such as tuples or `Maybe`,
        or constrain a fresh variable to the term and read that variable afterwards.
        An implicit recheck could switch models or drop assumptions.

      - `getUnsatCore`, `getProof` and `getInterpolantMathSAT` require an `Unsat` result
        for the current assertion stack.

      - `getAbductNext` requires a successful abduct in the current context. Restart
        with `getAbduct` after changing assertions, declaring a symbol or checking
        satisfiability.

      - `SChar` now uses Z3's native `Unicode` sort, fixing equality of character-indexed
        arrays. Use Z3 for character terms. String indexing with `(!!)` or `elemAt`
        produces them, as can `reverse`, `map`, `filter`, folds, `elem`, `all` and `any`.
        On cvc5, use `listToListAt` for a one-character substring. Whole-string operations
        still work. Set `supportsChars` in custom `SolverCapabilities` records.

      - SMT array indices can no longer contain rationals or sets of floats. Their SMT
        encodings used to admit invalid indices where two arrays can differ even if they
        agree at every valid index. Rational elements, `SSet Rational`, concrete
        evaluation and C generation are unaffected.

      - `EqSymbolic` derives `.===` field by field, independently of `.==`. Instances
        without `Generic` must define `.===`. Use `(.===) = (.==)` to keep the old
        default.

      - `OrdSymbolic` now accepts either `.<` or `.<=` as the minimal definition.
        The default `x .<= y` is `sNot (y .< x)`. Tuples, lists, `NonEmpty`, `Maybe`
        and `Either` follow GHC's ordering when a field is NaN.

      - `safe` and `safeWith` now check assertions in returned values. Results must
        support `output`. For custom types, output the symbolic fields and return `()`.

      - Replace `maxBVWith` and `minBVWith` with `maxBV` and `minBV` inside `runSMTWith`.

      - Removed `symWithKind` from `SMTDefinable`. It was an internal helper for `sCase`.

      - SBV reserves `Unicode` as a sort name and `sbv.`, `sN`, `lN_sN` and `argsN` for
        internal names. It also checks SMT-LIB sort names, `true` and `false`.
        User declarations cannot shadow theory symbols such as `bvadd`, even
        in logics where the solver would allow them.
        SBV rejects names containing `|`, `\` or control characters, conflicting
        declarations and distinct `mkSymbolic` types sharing an unqualified name.

      - If overriding `SBV_CVC5_OPTIONS`, include `--arrays-exp` for constant arrays.

      - Diagnostics now spell `Counterexample` without a hyphen.

      - TP checks proof scope, `recall` types and induction base cases more strictly. Give
        distinct functions distinct names within `runTP`. `rootOfTrust` now lists user
        axioms and the assumptions behind strong induction measures.

      - `Proof` no longer permits changing the proposition through record updates or
        `coerce`. Use `proofOf` as before to read the proof object.

      - `MeasureHelper` is abstract. Use `measureLemma` or `measureLemmaWith` with
        axiom-free proofs. Termination checks reject circular or unchecked dependencies,
        unguarded recursive field accesses and recursion under quantifiers or
        `lambdaArray`. Use contracts for self-referential measures and `sCase` for
        constructor guards. Mutual recursion on ADTs checks structural descent
        directly, avoiding a hang in Z3.

      - Mutual recursion now checks each supplied termination measure. A failed
        measure rejects the definition even if an automatic measure would work.

      - Use TP for infinite lists, productive functions and floating-point enumerations.
        Outside TP, use `constrain $ n ./= m` to exclude zero steps in `[n, m .. k]`.

      - `Lists.CountOutAndTransfer` moved to `TP.CountOutAndTransfer`. Replace `coatCheck
        n` with `runTP coatCheck`. New TP examples cover list deletion, the horses
        induction fallacy and the AES-128 round trip.

      - Equal rationals are interchangeable in containers and function arguments. Improved
        linear rational solving and fixed negative denominators. Rational division by zero
        is an error for literal zero, unspecified for symbolic zero and fatal in C.
        `sRealToSRational` is unspecified for irrational inputs.

      - Tightened validity checks in nested and recursive ADTs. Use `.===` for object
        equality on ADTs containing floats. Float sets merge signed zeros and exclude NaN.
        Proofs reject sets of composite elements containing floats. `full` and
        `complement` work on character sets in Z3 but require concrete evaluation for
        rationals.

      - Character and string literals reject code points above `0x2FFFF`. Out-of-range
        `chr` is unspecified. Symbolic `chr` requires uninterpreted functions. Fixed
        backslash escaping. SBV now uses SMT-LIB's `str.to_int` and `str.from_int` in
        place of `str.to.int` and `int.to.str`.

  * TP restores proof settings after `recall` fails. Retries recheck any function
    whose termination proof failed.

  * `wpProve` checks every measure component and nested loop termination. `traceExecution`
    checks invariants after the final iteration.

  * Bounded model checking stops on an impossible start and checks for dead ends.

  * Fixed `select` table names colliding with user symbols. `sEnum` now accepts
    commas and nested ranges inside expressions.

  * Float equality in literal lists and nonrecursive ADTs follows Haskell for
    signed zeros and NaNs. Use `Data.SBV.List.listEq` for symbolic lists of floats.

  * `getAssignment` and `getUnsatCore` hide internal names. Abducts use input names.

  * `allSat` tracks equality of uninterpreted values across variables, named constants,
    tuples, ADTs and lists. It rejects blocking arrays or sets containing uninterpreted
    sorts. The summary names excluded functions and reports `Unknown`.

  * `allSat` handles quoted function names and quantifier-free logics such as `QF_UFBV`.
    Use the original names without SMT quoting for model lookups and `isNonModelVar`.
    It can also block closed function models such as `f x = x`. `getFunction`
    decodes large Z3 tables with nested `let` bindings.

  * Model extraction rejects mismatched types and incomplete parses. Fixed decoding of
    character sets and rationals read after reals. Duplicate model names now get suffixes
    such as `_0` and `_1` so dictionary lookups retain every value.

  * Fixed model lookup when solvers omit optional quotes. Numeric-looking names now
    work in models, unsat cores and assignments. Fixed decoding of ADT constructors
    named like rounding modes. Binary and hex output handle composite values.

  * `validateModel` handles constraints between input declarations. `modelExists` recognizes
    `DeltaSat`. Queries diagnose missing models after `Unsat` or `Unknown`.

  * Fixed logic selection for recursive functions, floating-point queries and
    floating point mixed with arrays, uninterpreted functions or `select` tables.

  * Automatic termination checks no longer request counterexamples for failed
    guesses. This fixes `maximum` on symbolic lists of strings with Z3. Termination
    checks now preserve `select` tables.

  * `getOptimizeResult` supports all optimization styles in queries. Pareto searches
    retain completed fronts on `Unknown`. `getSMTResult` and `caseSplit` report extension
    fields.

  * Queries now reject symbolic variables from a different solver run and register
    new expressions used by `Trans.sObserve`.

  * `softConstrain` reports unsupported solvers directly. Solver transcripts now
    have a single footer when a query throws an exception.

  * Cancelling a query stops the solver process. Broken pipes now preserve the
    solver's final diagnostic.

  * Fixed nested timeouts and lost definitions, tables and restrictions across `pop` and
    `resetAssertions`. The latter also preserves objectives.

  * Fixed unsafe quoting in labels, observations, objectives and soft assertion groups,
    and accidental reuse of conflicting `smtFunction` definitions. SBV diagnoses
    collisions between named constraints and internal nodes.

  * Fixed hangs on double quotes in SMT names and, with cvc5, semicolons
    in strings and quoted names.

  * Fixed false proofs from `select` with signed indices and wraparound in
    `Mergeable.select`. Fixed `distinctExcept` on literals and floats, `distinct` on
    tuples containing floats, set predicates on float sets and strong equality for `Maybe`.

  * Added `Data.SBV.List.delete`. Fixed list difference, floating-point comparisons and
    extrema, folds with captured variables, and `null` in generated C.

  * `sCase` and `pCase` share the scrutinee, avoid variable capture and distinguish
    user datatypes from built-ins with the same name.
    Fixed `sCase` treating the last pattern on a tuple or single-constructor ADT as
    a catch-all. Internal fallback values no longer appear in models or multiply
    `allSat` solutions.

  * Tuples and literal lists can order `Maybe`, `Either` and enumeration fields.
    `mkSymbolic` diagnoses operator constructors such as `:+:`.

  * Fixed `complement` on `SWord 1` in both C backends.

  * Fixed `.===` and `./==` in generated C for Booleans, native bit-vectors,
    mapped integers and mapped reals, along with `(.:)`, `map` and `filter` on strings.

  * Generated C supports tuple equality, indexing an `SList String` and `distinct` on ADTs.

  * C generation checks driver values and external identifiers and renders the
    complete program or library before writing files.
    Fixed `sFromIntegral` in generated C for wide integers and floating-point formats.
    Only library components that use LibBF include its header.
    Empty-list `minimum` and `maximum` and failed `lookup` now report a runtime error.

  * Generated C now preserves short-circuit evaluation when simplifying Boolean `ite`.
    Reading a field of the wrong constructor reports both constructors and the
    source location, then exits.
    Nested `sCase` patterns now compile to C and report an error if no alternative matches.

  * Fixed `toSFloat` rounding, NaN ranges, rotations and signed `IntN` arithmetic. Dynamic
    `svQuot` and `svDivide` follow SMT-LIB for bit-vector division by zero.

  * Fixed `sFromIntegral` to `SFloatingPoint` and heap exhaustion in `sSetBitTo`
    with out-of-bounds indices.

  * Added `IEEEFloatConvertible` instances for `WordN n` and `IntN n`.

  * Fixed dynamic `svFPMin` and `svFPMax` on opposite signed zeros, and `negate`
    and `abs` on algebraic roots.

  * Fixed `popCount` on concrete `SInteger` values and bit-vector shifts by large
    integer literals. `sDivides` now consistently rejects zero divisors.

  * Haskell test vectors now support exact rational `SReal` values.

### Version 14.9, 2026-10-28

  * Add `Documentation/SBV/Examples/TP/Huffman.hs`, proving optimality of Huffman coding.

  * Add `Documentation/SBV/Examples/Puzzles/Rubik.hs`, with examples of bounded shortest
    and two-phase solutions for Rubik's Cube.

  * Fix compilation with GHC 9.14.2, whose deepseq deprecates `NFData` instances
    for function types. Thanks to the Stackage curators for the report.

  * Model validation (`validateModel`) now handles many more programs: models
    with uninterpreted constants and functions (also in `allSat`), comparisons
    of uninterpreted-sort values, floating-point operations with any rounding
    mode, `fpFMA`, and overflow checks. When a model can't be validated, the
    error now says why; for instance, when the model relies on a value SMTLib
    leaves unspecified, such as an ADT field accessed with the wrong constructor
    or the head of an empty list.

  * Fixed a crash when validating models of programs that use recursive
    `smtFunction` definitions.

  * Floating-point operations on `SFloat` and `SDouble` now evaluate concretely
    with all rounding modes, and `fpFMA` evaluates concretely for all
    floating-point types. Overflow checks in `Data.SBV.Tools.Overflow` and set
    operations mixing complemented and regular sets also evaluate concretely.

  * Fixed `fpFromDouble`, which tagged its result with one extra bit of
    precision, so later arithmetic on it could round incorrectly.

  * Fixed concrete equality of arrays, which could report equal arrays as
    different when one of them had an explicit entry holding the default value,
    as in `a .== writeArray a k (readArray a k)`, including when such arrays are
    nested inside other arrays. Concrete array equality is also decided in more
    cases when the arrays have different defaults: arrays indexed by `Integer`,
    `String`, list, or rational values are then unequal, and for bit-vector,
    `Bool`, or enumeration indexes, the result is decided by checking whether
    the explicit entries cover every index.

  * [BACKWARDS COMPATIBILITY] `SMTModel` has a new field, `modelUIBindings`.
    Code that constructs or pattern-matches `SMTModel` positionally needs to
    account for it.

### Version 14.8, 2026-09-25

  * The main change in this release is a new C backend, with much broader
    support for SBV programs, including arbitrary-width bit-vectors, recursive
    functions, ADTs, and higher-order specializations. This was largely developed
    with LLM assistance. The original backend remains available through
    `Data.SBV.Tools.CodeGen.Legacy`, but we recommend the new backend and welcome
    reports of any issues. See below for specific changes.

  * [BACKWARDS COMPATIBILITY] `Data.SBV.Tools.CodeGen` now selects a new C compiler.
    Import `Data.SBV.Tools.CodeGen.Legacy` to keep using the original one, including
    its low-level compilation functions.

    The new compiler supports standalone programs and static libraries using
    arbitrary-width bit-vectors, native and arbitrary-format floating point, exact
    integers and rational-valued reals, strings, lists, sets, tuples, ADTs, arrays,
    recursive function definitions, closed array lambdas, and SBV's firstified
    higher-order functions. Unsupported constructs, including solver-only features
    and captured array lambdas, produce explicit errors.

    Unmapped `SInteger` and rational-valued `SReal` now use GMP instead of being
    rejected. Keep `cgIntegerSize` or `cgSRealType` if native, precision-losing
    representations are intentional. Arbitrary-format floats and rounding-sensitive
    floating operations require LibBF; native bit-vector programs need neither.

    Regenerate C sources and headers together; generated type and helper names
    have changed.
    Detected runtime failures terminate the process; there is no error-return API.
    See `Data.SBV.Tools.CodeGen` for supported features, dependencies, and the
    ownership rules for composite values.

  * Generated floating-point code supports all five SBV rounding modes, including
    conversions and fused operations. Ordinary `SFloat` and `SDouble` arithmetic
    retains native C types. Callers and callbacks must preserve `FE_TONEAREST`;
    builds must disable implicit contraction and fast-math. Generated Makefiles
    supply the contraction flag. These restrictions do not apply to integer-only
    programs. `CgLongDouble` conversions support binary64, x87 extended, and
    binary128 target formats.

  * The new C compiler supports regex matching without an additional dependency.
    `cgSetRegexLimits` (named settings) and `cgRegexLimits` control generation
    budgets without limiting runtime string length. Direct array equality is
    supported for finite key domains, with a configurable `cgArrayEqualityLimit`.
    Exceeding these limits produces a generation error, not an approximation.

  * Generated C libraries rebuild correctly after component or header changes.
    Required libraries and `cgAddLDFlags` settings are kept in `SBV_LIBS`, so
    caller-supplied `LDFLAGS` no longer discard them. Use `SBV_LIBS` to override
    dependency discovery when integrating a custom installation.

  * Fix incorrect C results for pseudo-Boolean comparisons with large totals and
    native-mapped real-to-integer flooring. Generated diagnostic labels and
    assertion messages safely handle special characters.

  * ADTs containing other ADTs inside tuples, lists, sets, or arrays no longer
    need unrelated uses or explicit type registration to work reliably.
    This also applies to literal-only computations and to named and unnamed
    query-mode fresh variables.

  * Fixed a Z3 declaration error for types that recurse through a parameterized
    type such as `Maybe` or `Either`. For example, SBV now declares `Maybe`
    separately before declaring `data T = T Integer (Maybe T)`.

  * Functions defined with `smtFunction` and its variants can now be first used
    in query mode without calling `registerFunction` beforehand.
    Thanks to David Van Balen for reporting [issue #815](https://github.com/LeventErkok/sbv/issues/815).

  * Fix constant folding of integral literals converted with `toSFloatingPoint`
    under non-default rounding modes, including overflow. Integral conversions
    with `toSFloat` and `toSDouble` now also fold in all five rounding modes.

  * Fix literal regex matching involving universal, complement, difference, and
    intersection expressions inside concatenations and repetitions. Empty
    concatenations (`Conc []`) now serialize correctly; invalid `Loop` and
    `Power` bounds are rejected consistently.

  * Fix first use of rational types in query mode, including rational fields
    nested in other types. `registerType` now works inside queries and can
    be safely repeated.

  * `registerFunction` no longer rules out NaN results for floating-point
    functions.

  * `getFunction` now preserves the current model and handles
    uninterpreted argument sorts and quoted function names correctly.

  * [BACKWARDS COMPATIBILITY] `getFunction` now rejects unregistered functions.
    Use the function in a constraint or call `registerFunction` before checking
    satisfiability. Custom `SMTFunction` instances overriding `sexprToFun` must
    accept an additional function-name argument.

  * New example: `Documentation.SBV.Examples.ADT.Shapes` demonstrates symbolic
    pattern matching and enumerating datatype values with `allSat` and query mode.

### Version 14.7, 2026-08-31

  * Fix https://github.com/LeventErkok/sbv/issues/813. Thanks to David van Balen for reporting.

  * Add support for sets and arrays as ADT fields: A type declared via `mkSymbolic` can now
    have `RCSet` and `ArrayModel` valued constructor arguments.

### Version 14.6, 2026-08-18

  * New TP example: Binary trees (`Documentation.SBV.Examples.TP.Tree`). Proves that mirroring
    a tree is an involution, that it preserves the tree's size, and that the in-order traversal
    of a mirrored tree is the reverse of the original's.

  * `Data.SBV.TP` now exports `atProxy`, which annotates a proof name with the type it is being
    run at: `atProxy (Proxy @a) "myLemma"` gives `myLemma @Integer` when `a` is `Integer`. Handy
    for polymorphic lemmas that get used at several types within a single proof, so each instance
    shows up under its own name in the transcript.

  * Add `(.**)`, integer exponentiation following SMT-LIB's `**` operator over the `Int` theory.
    Unlike `(.^)` (which mirrors Haskell's `^` and requires a non-negative, non-symbolic exponent),
    `(.**)` is total and places no restriction on the exponent: it may be negative or symbolic. When
    both arguments are concrete and the exponent is non-negative, the result is computed directly;
    otherwise the application is emitted as SMT-LIB's `**` for the solver to interpret. Note that no
    current solver supports `**`, so symbolic (or negative) exponentiation will typically come back
    as `unknown` (or be rejected) until backend support arrives. Thanks to Ryan Scott for the pointer.

  * [DEVELOPERS ONLY] SBV used to rely on latest z3 compiled from github master. While this was
    important as tools matured, it also created extra-work to keep track of daily z3 changes. Starting
    with this release, we'll track only officially released latest version of z3, which should bring
    more stability to both the build process and end users who most likely download binaries of z3.
    This is also true for other solvers we support, i.e., we'll track only the officially released
    versions, instead of their latest source code.

### Version 14.5, 2026-07-26

  * Add `sRationalToSReal` and `sRealToSRational`, converting between symbolic rationals and
    reals. The rational-to-real direction is always exact. The real-to-rational direction is
    exact for reals that are rational (introducing a defining constraint for symbolic inputs);
    note that applying it to an irrational value renders the problem unsatisfiable.

  * Add the `smtLib2Compliant` field to `SMTConfig` (default: `True`), controlling whether SBV
    asks the solver to be strictly SMTLib2 compliant. Turning it off can help with solvers (e.g.,
    z3) that otherwise mishandle overloaded operators when integers and reals are mixed in the
    same problem.

  * Add `sRealToSIntegerRM` and `sRationalToSIntegerRM`, which convert a real/rational to an
    integer using a symbolic rounding-mode argument, along with the helper `sCaseRoundingMode`
    for dispatching on a symbolic `SRoundingMode`. Thanks to Ryan Scott for the implementation.

  * [BACKWARDS COMPATIBILITY] The real-to-integer flooring function `sRealToSInteger` has been
    renamed to `sRealToSIntegerFloor`, for consistency with the new `sRealToSIntegerCeiling`,
    `sRealToSIntegerTruncate`, etc. (and with the rational counterparts below). If you use
    `sRealToSInteger`, simply replace it with `sRealToSIntegerFloor`; the behavior is unchanged.

  * Export the individual real-to-integer and rational-to-integer rounding functions, in addition
    to the rounding-mode-dispatched versions above: `sRealToSIntegerFloor`, `sRealToSIntegerCeiling`,
    `sRealToSIntegerTruncate`, `sRealToSIntegerRoundAway`, `sRealToSIntegerRoundToEven`, and the
    rational counterparts `sRationalToSIntegerFloor`, `sRationalToSIntegerCeiling`,
    `sRationalToSIntegerTruncate`, `sRationalToSIntegerRoundAway`, and `sRationalToSIntegerRoundToEven`.

  * Fix `svDivide` (i.e., `/` on unbounded integers in `Data.SBV.Dynamic`), which used flooring
    (`div`) on concrete integers instead of the Euclidean division that its symbolic counterpart
    (and `svQuot`) implements. The two now agree, always yielding a non-negative remainder.
    Thanks to Ryan Scott for the report.

  * Improve the Haddocks for `sQuot`, `sDiv`, `sRem`, `sMod`, and related functions, clarifying
    the truncating- vs. flooring-division distinction and documenting that the `Data.SBV.Dynamic`
    operations `svQuot`, `svRem`, and `svQuotRem` behave differently from their `s`-prefixed
    counterparts on unbounded integers. Thanks to Ryan Scott for the implementation.

### Version 14.4, 2026-07-03

  * Add `curry` and `uncurry` (for symbolic 2-tuples) and `curry3` and `uncurry3` (for
    symbolic 3-tuples) to `Data.SBV.Tuple`, mirroring `Prelude.curry`/`Prelude.uncurry`.

  * New example `Documentation.SBV.Examples.BitPrecise.Adders`, building ripple-carry and
    carry-lookahead adders out of logic gates and proving them correct (equal to bit-vector
    addition, equal to each other, and the carry-out equal to the overflow flag) fully
    automatically by bit-blasting.

  * New example `Documentation.SBV.Examples.TP.Adder`, the inductive companion to the above:
    it models the operands as arbitrary-length symbolic bit lists and proves, for all widths
    at once, that a ripple-carry adder computes the integer value of the bits, and that a
    parallel-prefix (carry-lookahead) tree computes the same carry as the ripple---resting on
    the associativity of the generate/propagate carry operator.

  * Use str.to_re (instead of str.to.re) in regular-expression construction, which is the standard
    naming in SMTLib2. Thanks to May Torrence for reporting the discrepancy.

### Version 14.3, 2026-06-19

  * Improve fpRoundToIntegralH to remove redundant internal check. Thanks to Ryan Scott for the report.

  * Add support for arctan/arcsin/arccos in CVC5. Thanks to Ryan Scott for pointing out support for it.

  * Improved backend-solver communication so that if a solver returns an error message SBV now makes
    sure it gets captured and displayed properly before the solver-process itself terminates.

  * Drop support for pi as an SReal: The whole premise of SReal is it represents algebraic-reals
    (i.e., those that are roots of polynomials) exactly. But pi is not representable as such, since
    it's transcendental. Older versions of SBV used an approximation, but that's confusing to say
    the least, and downright wrong. Note that you can still use pi at floating-point types, where
    precision loss is built into the semantics.

  * Fix the enumeration quasi-quoter for a zero step: `[sEnum| 1, 1 .. 5 |]` is now the
    (semantically infinite) list of 1's, instead of the empty list.

  * Soundness fix for termination measures: a real-valued measure is now rejected at compile
    time. The reals are not well-ordered (an infinite descending chain like 1, 1/2, 1/4, ...
    never reaches a minimum), so a non-negative, strictly-decreasing real measure does not
    imply termination. Use an integer-valued measure instead.

  * Termination measures may now be given over the bounded bit-vector types (`Word8`..`Word64`,
    `Int8`..`Int64`, `WordN n`, `IntN n`), in addition to the integer/float types supported before.

### Version 14.2, 2026-06-05

  * Fix float to integer conversions, which were ignoring the rounding mode previously. Thanks to
    Ryan Scott for the report.

  * Fix the implementation of properFraction for arbitrary-sized floats. Thanks to Ryan Scott
    for the report and the fix.

  * Fix a bug in pCase, where SBV was over-approximating the bound variables, causing the
    unused-variable warning checker to flag branches unnecessarily in generated code.

  * New TP example: Run-length encoding roundtrip (`Documentation.SBV.Examples.TP.RunLength`).
    Proves that `decode (encode xs) == xs` for a run-length encode/decode pair.

  * New TP example: Two-stack queue (`Documentation.SBV.Examples.TP.Queue`).
    Proves that a queue implemented with two lists (front/back) correctly implements
    FIFO semantics via an abstraction function.

  * New cabal flag `compile_examples` (default: True) controls whether the
    `Documentation.SBV.Examples.*` modules are built as part of the library.
    Disable with `-f-compile_examples` when using SBV as a dependency to skip
    compiling the example modules. Thanks to Robin Webbers for the contribution.

  * Add more floating-point operations to `Data.SBV.Dynamic`. Thanks to Ryan Scott for the patch.

### Version 14.1, 2026-05-04

  * [BACKWARDS COMPATIBILITY] Removed `tpRibbon`. The ribbon length for TP proof
    output is now auto-computed from the proof structure via a lightweight dry-run
    pass. Users no longer need to manually set it.

  * New TP combinators `whenDryRun` and `unlessDryRun` allow user code to guard
    actions (e.g., proof tree printing) that should only run during the real pass of a TP
    based proof.

  * TP `pCase` now supports nested `case` expressions as proof case-splits,
    mirroring how `sCase` treats nested `case` as symbolic cases.

  * Consolidated internal solver IPC timeouts into named constants.
    Set the environment variable `SBV_COMM_TIMEOUT_FACTOR` to scale them (e.g., `2` to double).

  * Better handling of logic-strings, accommodating solver differences. Thanks to Ryan Scott for the report.

  * Fixed a bug in fpRemH, which calculates the floating point reminder for concrete values. The result
    was rounded twice, which is against the specification. Thanks to Ryan Scott for the report and the fix.

  * Simplify how floating-point literals are printed. The older method worked for Z3/CVC5, but not for Bitwuzla.
    Thanks to Ryan Scott for the report and the fix.

  * Fix the definition of sRealToSIntegerTruncate to do proper truncation. Thanks to Ryan Scott for the
    report and the fix.

### Version 14.0, 2026-04-01

  * [BACKWARDS COMPATIBILITY] The most important change in this release is how SBV treats
    function definitions via `smtFunction` and its variants. In prior versions, these definitions were
    directly translated to SMT-lib, without checking that they actually terminate. Starting with
    this release, SBV now requires all functions to terminate (with an escape hatch where the user
    explicitly opts out), and it proves it for all functions involved in a proof. SBV guesses
    and verifies a termination measure, and in case it can't do so will tell the user to supply
    their own version. This major departure from the old style of ignoring termination is a step
    towards incorporating a better architecture for much improved (semi-)automated theorem proving
    in SBV. See below for more details.

  * [BACKWARDS COMPATIBILITY] Major improvements to the `sCase` and `pCase` quasi-quoters:
    - Type prefix is no longer required; the type is inferred automatically
      from the patterns. Old syntax: `[sCase|Expr e of ...]`. New syntax: `[sCase| e of ...]`.

    - Wildcard-only patterns are now supported. An unguarded wildcard generates the rhs directly,
      while guarded wildcards produce an `ite`-chain (for `sCase`) or proof obligations (for `pCase`).

    - Built-in types are now supported: `Maybe`, `Either`, `List`, and `Tuple2` through `Tuple8`.
      Nested patterns across built-in types are also supported (e.g., `Just (x:_)`, `Left (a, b)`).
      For single-constructor types, the generated code omits the redundant constructor tester guard.

    - Primitive types are now supported: `Bool`, `Integer`, `Char`, and `String`. Patterns can use
      `True`/`False`, integer literals, character literals, string literals, variable bindings,
      and wildcards.

       ```haskell
       [sCase| m of         [sCase| x of      [sCase| xs of                [sCase| c of
          Nothing -> 0         0 -> sTrue        []      -> 0                 'a' -> 1
          Just x  -> x + 1     _ -> sFalse       x : xs' -> x + f xs'         'b' -> 2
       |]                   |]                |]                               _   -> 0
                                                                           |]

       [sCase| x of                            [sCase| x of
          _ | x .> 0 -> x                         0         -> y
            | sTrue  -> -x                        _ | x .> y -> x
       |]                                           | sTrue  -> y
                                               |]
       ```

    - As-patterns (`x@pat`) are now supported in both top-level and nested positions.
      The as-name is bound to the scrutinee (top-level) or accessor (nested) via a
      let-binding, which is elided when the name is unused. This works with all pattern
      types: constructors, tuples, lists, wildcards, and in combination with nested `case`
      expressions.

       ```haskell
       [sCase| xs of
          a : tl@(_ : _) -> a + case tl of
                                   b : _ -> b
                                   []    -> 0
          _ : _           -> 0
          []              -> 0
       |]
       ```

    - Plain `case` expressions inside `[sCase|...|]` and `[pCase|...|]` are now automatically
      treated as symbolic case-splits. This works around GHC's quasi-quoter nesting limitation
      (`[sCase|` cannot contain `|]`), and makes nested symbolic case expressions natural:

       ```haskell
       [sCase| e of
          Zero      -> case m of
                         Nothing -> 0
                         Just v  -> v
          Num k     -> k
          Add a b   -> t a m + t b m
       |]
       ```

      All `case` expressions inside `sCase` and `pCase` become symbolic; use a `let` or helper
      function for regular Haskell case expressions.

  * Improved documentation for `lambdaArray`, explaining the model-theoretic distinction
    between the pure array theory (`select`/`store`/`const`) and the richer setting where
    arrays are identified with function spaces.

  * [BACKWARDS COMPATIBILITY] `recall` and `recallWith` no longer take a `String` argument.
    A recalled proof is now automatically cached and reused if the same proposition is
    encountered again. `tpNoCache` has been removed.

  * SBV now detects conflicting `smtFunction` definitions: if two calls use the same SMT
    name but have different bodies, an error is raised. Identical re-registrations (which
    happen naturally with recursive functions) remain allowed.

  * SBV now automatically checks termination of recursive functions defined via `smtFunction`.
    A measure (a non-negative expression that strictly decreases at each recursive call) is
    guessed automatically from argument types when possible. For functions that need an explicit
    measure, use `smtFunctionWithMeasure`:

    ```haskell
    ld = smtFunctionWithMeasure "ld" (\k n -> (n - k) `smax` 0, [])
       $ \k n -> ite (n `sMod` k .== 0) k (ld (k+1) n)
    ```

    When the measure requires inductive properties to verify, supply TP proof actions as helpers
    via `measureLemma`/`measureLemmaWith`:

    ```haskell
    normalize = smtFunctionWithMeasure "normalize"
                  ( \f -> tuple (ifComplexity f, ifDepth f)
                  , [measureLemma ifDepthNonNeg, measureLemma ifComplexityPos]
                  )
              $ \f -> ...
    ```

  * For nested recursive functions (like McCarthy's 91 function) where the termination argument
    depends on the function's return value at smaller inputs, use `smtFunctionWithContract`. This
    takes a measure and a contract (post-condition) that are verified simultaneously via well-founded
    induction:

    ```haskell
    mcCarthy91 = smtFunctionWithContract "mcCarthy91"
                   ( \n -> 0 `smax` (101 - n)
                   , \n r -> n .<= 100 .=> r .== 91
                   , []
                   )
               $ \n -> ite (n .> 100) (n - 10) (mcCarthy91 (mcCarthy91 (n + 11)))
    ```

  * Productive (corecursive) functions can now be defined via `smtProductiveFunction`. Unlike
    terminating functions, productive functions need not have a base case — they may produce
    infinite output, so long as every recursive call is guarded by a data constructor.

  * New function `smtFunctionNoTermination` for defining recursive SMT functions without any
    termination check. The function is emitted as `define-fun-rec` and the user takes
    responsibility for well-definedness. Use this for functions where termination is believed
    but cannot be proven. Any TP proof that depends on such a function will be marked as
    `[Modulo: <name> termination]` instead of `[Proven]` in its root of trust.

  * New example `Documentation.SBV.Examples.TP.Countdown`, proving properties of a
    list-building countdown function using induction.

  * New example `Documentation.SBV.Examples.TP.NatStream`, demonstrating `smtProductiveFunction`
    with the infinite stream `nats n = [n, n+1, n+2, ...]` and proofs about its head, length, and
    element access.

  * New example `Documentation.SBV.Examples.TP.MutualCorecursion`, demonstrating mutually
    corecursive productive functions. Two functions `ping` and `pong` take turns producing
    elements of a stream, and we prove elementwise equality and that the k-th element of
    `ping n` is `n + k`.

  * New example `Documentation.SBV.Examples.TP.Collatz`, using `smtFunctionNoTermination` to
    define the Collatz function (whose termination is a famous open problem) and proving that
    all powers of two reach 1.

### Version 13.6, 2026-03-02

  * The `sCase` quasi-quoter now supports nested constructor patterns. Sub-patterns
    in a constructor match can themselves be constructors, including nullary ones. For example:

    ```haskell
    normalize f = smtFunction "normalize" $ \f ->
      [sCase|Formula f of
        If (If p q r) left right -> normalize (sIf p (sIf q left right) (sIf r left right))
        If c          left right -> sIf c (normalize left) (normalize right)
        _                        -> f
      |]
    ```

    Nested patterns generate appropriate `isCstr`/`getCstr_i` guards and let-bindings
    automatically. Pattern guards (`, e1, e2`) may also be used alongside nested patterns.
    Additionally, `| True` is now accepted as a synonym for `| sTrue` in guards.

  * The `sCase` quasi-quoter now supports integer and string literal patterns in nested
    positions (and at the top level inside a constructor). For example:

    ```haskell
    p e = [sCase|Formula e of
             Val 0         -> 100          -- fires when the Val field equals 0
             Val 1         -> 200          -- fires when the Val field equals 1
             Add (Val 0) r -> eval r       -- nested literal: fires when left child is Val 0
             _             -> eval e
          |]
    ```

    A literal sub-pattern desugars to a symbolic equality guard (`getC_i e .== lit`),
    so the exhaustiveness checker correctly requires a fallback for any constructor
    that only appears with literal sub-patterns.

  * Add the `pCase` quasi-quoter for proof case-splits. Same syntax as `sCase`, but
    generates `cases [cond ==> proof, ...]` instead of `ite` chains. Wildcards are
    allowed as the last arm (with or without guards), generating a negated disjunction
    of all prior guards to do fall-thru proofs.

  * Add minimum and maximum to Data.SBV.List. If they receive empty list as argument,
    then the result is underspecified, i.e., can be any value of the element type.

  * Add mapConcat to Documentation.SBV.Examples.TP.Lists, which proves the theorem
    `map f . concat = concat . map (map f)`.

  * Add Documentation.SBV.Examples.TP.Kadane, proving the correctness of Kadane's algorithm
    for computing the maximum segment sum. The proof uses a generalized invariant lemma to relate
    the accumulator-based implementation to the specification. (This proof was completed with
    assistance from Claude, in particular the part where we had to come up with the invariant
    about the helper function.)

  * Add Documentation.SBV.Examples.TP.Coins, proving the classic coin change theorem: for any
    amount n >= 8, you can make exact change using only 3-cent and 5-cent coins. Inspired by
    an Imandra example at <https://github.com/imandra-ai/imandrax-examples/blob/main/src/coins.iml>.

  * Add Documentation.SBV.Examples.TP.Ackermann, proving the relationship between Ackermann's
    original function and R. Peter's version (1935). Inspired by an Imandra example at
    <https://github.com/imandra-ai/imandrax-examples/blob/main/src/ackermann.iml>. This proof
    was developed by Claude with minimal user prompting and guidance.

  * Add Documentation.SBV.Examples.TP.PigeonHole, proving the pigeonhole principle: If a list
    of numbers sum up to more than the length of the list, then some cell must have a value
    greater than one.

  * Add Documentation.SBV.Examples.TP.TautologyChecker, a verified tautology checker for
    propositional formulas using an unordered BDD-style SAT solver approach. The proof establishes
    both soundness (if the checker says a formula is a tautology, it evaluates to true under all
    bindings) and completeness (if the checker says a formula is not a tautology, falsify returns
    a counterexample binding). Inspired by an Imandra example at
    <https://github.com/imandra-ai/imandrax-examples/blob/main/src/tautology.iml>, originally
    based on Boyer-Moore '79. This proof was developed with Claude's assistance.

  * Add Documentation.SBV.Examples.TP.ConstFold, proving the correctness of a constant-folding
    optimizer for a simple expression language with variables, constants, arithmetic, and let-bindings.
    The optimizer performs bottom-up simplification including arithmetic identities (e.g., addition/
    multiplication by 0 or 1, constant propagation) and let-folding (inlining `Let x (Con v) b` via
    capture-avoiding substitution).

### Version 13.5, 2026-01-26

  * Replace internal SMT-lib program representation from plain String to Text. This
    should improve performance and memory behavior in certain cases. Since solver time
    dominates for most cases, this is not going to be noticeable by end-users, except
    for very large programs. In any case, it should at least improve memory usage.
    NB. Historical note: Most of these transformations were done by Claude code; the
    era of AI coding had its first contributions to SBV. I' duly impressed by Claude's
    ability to understand and manipulate Haskell. (I also tried Gemini, which was less
    successful, compared to Claude.) I, for one, welcome our new computer overlords.

  * Added Documentation.SBV.Examples.TP.UpDown.hs, demonstrating proof of a a couple of
    list-processing functions together with naturals using TP. The problem itself is inspired
    by a midterm exam question for an ACL2-class taught by J Moore at UT Austin back in 2011;
    a minor tribute to J's amazing legacy.

### Version 13.4, 2026-01-09

  * Remove Eq constraint on readArray, generalizing it to arbitrary types for array-reads.

  * Added 'freeArray', which creates an array with no constraints at all. (Compare to 'constArray'.)
    Note that this is useful for expression contexts. If you're in a symbolic context (i.e., in
    the Symbolic monad), you can just use 'free' or 'sArray' as usual.)

  * Add missing instance of SatModel for Arrays. Thanks to Robin Webbers for the patch.

  * Export ArrayModel, so it can be programmatically processed after a call.

  * Moved Data/SBV/TP/List.hs to Documentation/SBV/Examples/TP/Lists.hs, which aligns better with the
    haddock documentation.

  * Fixed closure-version implementations of list functions filter, partition, takeWhile, and dropWhile.
    Thanks to amigalemming on github for the bug report.

  * Query mode now works with optimization directives. In this case, we perform lexicographic
    optimization. (Let me know if you need other methods.) The advantage of this is that calls
    to getValue works in this mode, so it is easier to access optimized model values. In case
    the optimal value is in an extension field (i.e., involves epsilon or infinity values),
    then calls to  getValue  will throw an error and alert the user. In this latter case, you
    should resort back to using the regular optimize calls.

  * Added new puzzle example: Documentation.SBV.Examples.Puzzles.SquareBirthday

  * Add recallWith to Data.SBV.TP, which allows you to change the solver in a recalled proof.

### Version 13.3, 2025-12-05

  * Added 'constArray', which allows creation of constant valued symbolic arrays. The definition
    is semantically equivalent to 'lambdaArray . const', but we generate simpler SMTLib code
    for it. For the general case of initializing an array with arbitrary functions, continue
    using 'lambdaArray'. Thanks to Robin Webbers for the patch.

  * Improved the infinite-number-of-primes theorem statement slightly.

### Version 13.2, 2025-12-02

  * Improve support for SMTDefinable class, allowing support for on-the-fly generated functions.
    Thanks to Eddy Westbrook for the patch. This should have no impact on existing code or usage,
    just allowing new use cases. Let us know if it breaks anything.

  * SBV now supports uninterpreted functions of arbitrary arities. (Previously, we had support for upto
    12 args; Eddy's work above generalized this to arbitrary arity.)

  * Added Documentation.SBV.Examples.TP.Primes, which formalizes prime numbers and proves that there are
    an infinite number of primes.

### Version 13.1, 2025-10-31

  * Tweaks to make sure SBV compiles with GHC 9.8.4. No other changes on top of 13.0 below.

### Version 13.0, 2025-10-31

  * SBV now supports algebraic data-types. A new function 'mkSymbolic' is introduced, which take a list of types
    and turns them into types that you can symbolically process. Clearly, Haskell ADTs are extremely rich:
    Parameterized, self-referential, and mutually-recursive datatypes are supported. GADTs and more complicated
    forms of data-types (with higher-order fields, for instance) are not supported. What SBV covers should handle
    most use cases, please get in touch if you have a use case that is currently not supported.

  * Introduced a new quasiquoter, named sCase, which allows writing case-expressions over symbolic ADTs. It supports
    wildcards and guards. It does not support pattern guards, nor complex patterns. (Each pattern is either a
    variable or an underscore.) Symbolic-boolean guards allow for concise expressions. This construct makes
    symbolic programming with ADTs easier.

  * Added examples under Documentation.SBV.Examples.ADT, demonstrating the use of basic ADTs and a case study
    of modeling type-checking constraints.

  * Added Documentation.SBV.Examples.TP.Peano, modeling peano numbers using an ADT and demonstrating many proofs.

  * Added Documentation.SBV.Examples.TP.VM demonstrating the correctness of a simple interpreter over an expression
    language with respect to a version that compiles the expression and runs the instructions over a virtual machine.

  * [BACKWARDS COMPATIBILITY] The old functions 'mkSymbolicEnumeration' and 'mkUninterpretedSort' are now removed,
    since their functionality is subsumed by 'mkSymbolic'.

  * [BACKWARDS COMPATIBILITY] Strong-induction now takes extra proof objects that can be used to establish that
    the measure provided is non-negative. This is usually not needed, so simply pass []. However, in case of strong
    induction over ADTs in particular, it can come in handy to aid the solver in establishing the given measure
    is valid.

### Version 12.2, 2025-08-15

  * Fix floating-point constant-folding code, which inadvertently constant-folded for symbolic rounding modes.

  * Euclidian modulus/division does not restrict division by 0. Following SMTLib, we allow sEDiv and sEMod
    to underconstrain the value if the divisor is 0. The main motivation for this is to allow for direct translation
    to SMTLib for these operations where solvers perform much better. Fixed the code to avoid unintended constant
    folding for the euclidian case.

  * Add missing Num instance for SRational and beef up test suite. Thanks to Jan Grant for reporting.

  * [BACKWARDS COMPATIBILITY] Reworked OrdSymbolic and Numeric instances, making them more robust. While this should
    be mostly invisible to end-users, you might have to add an extra 'FlexibleInstances' pragma that wasn't needed
    before. Please get in touch if you see inadvertent effects due to uses of symbolic ordering.

  * TP: Add tpAsms, which explicitly prints the assumption-proving step for each proof transition. Default is False,
    as assumptions are typically simple to prove. But if you use complicated booleans, this step can come in handy
    in seeing where a proof gets stuck.

  * TP: Add 'recall': Which turns of printing for a TP computation. This allows for non-verbose output in proof-scripts
    when we reuse an old proof. Note that this is safe: We still run the proof mentioned so any failures in it will
    be caught; it's just that we do it quietly to reduce verbosity in the re-calling proof.

  * TP: Add '|->': This is similar to '|-', except it applies to a boolean-chain of reasoning where each step is
    equivalent to the conjunction of the previous and the next. This allows for concise expression of boolean
    reasoning steps. See gcdAdd in Documentation.SBV.Examples.TP.GCD for an example.

  * Added Documentation.SBV.Examples.TP.GCD, which proves correctness and several other properties of Euclidian
    GCD algorithm. We also prove subtraction based and the so-called binary-GCD algorithms correct.

### Version 12.1, 2025-07-11

  * Add missing instances for strong-equality, extending it to lists/Maybe etc. (Only impacts floats and structures
    that contain floats.)

  * Be more careful about applications of equality when floats are involved. Previously, we were using regular SMTLib
    equality for structures. (i.e., lists of values or any other container that have a float element stored somewhere.)
    Unfortunately the IEEE-754 semantics for equality does not correspond to SMTLib's notion of equality in these
    cases, causing semantic differences. Now we are more careful, and we also warn the user about performance
    implications and ask them to use custom-functions instead.

### Version 12.0, 2025-07-04

  * [BACKWARDS COMPATIBILITY] Renamed KnuckleDragger to TP, for theorem-proving. The original name was confusing, and
    the design has diverged from Phil's tool in significant ways and goals.

  * TP:
      - Keep track of proofs with a unique id.
      - Removed theorem variants; lemmas are almost exclusively used and the only difference was in printing.
      - Add method rootOfTrust which can be used to retrieve uses of sorry in a proof. The idea is that
        to get a proof clean, you need to resolve all the proofs returned by this call.
      - Renamed kdShowDepsHTML to showProofTreeHTML. (Along with showProofTree which renders in ASCII.)
      - Renamed the unicode symbol for hints from ⁇ to ∵, which is more mathematical.
      - TP utils:
          - Add tpQuiet : quiets TP proofs
          - Add tpRibbon: simplifies setting the ribbon size in a proof.
          - Add tpStats : makes TP proofs print detailed statistics
          - Add tpCache : makes TP proofs use caching. This option can save time in re-running proofs. It comes
                with the proof-obligation on the user that all the name/type pairs used in lemmas are unique. See
                Documentation.SBV.Examples.TP.Basics for an example demonstration.
        Note that all these utils will be in effect with the closest call to runTP/runTPWith. If you change the
        solver for a specific lemma, we'll only change the solver, not TP-options.
      - Generalize various TP list/sort proofs.
      - Added qc/qcWith helpers, which allow you to run quick-check on specific proof steps
      - Added disp as TP helper: It allows you to print the value of arbitrary expressions if a proof-step fails. Good for debugging.

   * New TP examples:
      - Documentation.SBV.Examples.TP.Fibonacci:  Proving tail-recursive fibonacci is equivalent to textbook definition
      - Documentation.SBV.Examples.TP.Majority:   Proof of Boyer-Moore's majority selection algorithm correct.
      - Documentation.SBV.Examples.TP.McCarthy91: Proof of correctness for McCarthy's 91 function.
      - Documentation.SBV.Examples.TP.PowerMod:   Proving arithmetic properties relating power operation and modular arithmetic.
      - Documentation.SBV.Examples.TP.ReverseAcc: Proving the accumulating reverse definition is correct.
      - Documentation.SBV.Examples.TP.Reverse:    Proving a definition of reverse that uses no auxiliary definitions is correct.
      - Documentation.SBV.Examples.TP.SumReverse: Proving summing a list and its reverse are equivalent.

  * [BACKWARDS COMPATIBILITY] Reworked enum instances for symbolic values. Removed old Enum class instances for symbolic values,
    as that API is not compatible with symbolic values, and only worked when the arguments used were literal constants. There is
    now a new class 'EnumSymbolic' which has the exact same methods as 'Enum', except their types are more symbolic friendly. (For
    instance, enumerations produce symbolic ists.) These definitions are now much more symbolic/proof friendly as well. In particular,
    there is now an sEnum quasiquoter that allows you to construct symbolic enumerations of the form [|sEnum|a, b .. c|] etc., akin to
    regular Haskell enumerations but working on symbolic values and constructing symbolic lists. If you had old code that relied
    on Enum instances over constant symbolic values, you might have to use the underlying type for the enum, and then lift to
    the symbolic level. Please get in touch if this causes issues.

  * [BACKWARDS COMPATIBILITY] Remove Data.SBV.Tools.NaturalInduction. The functionality provided by this tool is much better
    addressed by TP'sinduction methods. If you were using this functionality and have problems
    porting to TP, please get in touch!

  * Added functions 'takeWhile', 'dropWhile', 'sum', 'product', 'last', 'replicate', '\\', upFromTo, upFrom,
    downFromTo, and downFrom to Data.SBV.List; corresponding to the symbolic equivalents of usual list processing functions.

  * [BACKWARDS COMPATIBILITY] Removed Data.SBV.String, and unified list and string functions just as in Haskell. This was a
    long-time wart in SBV, where we distinguished strings and list of characters since SMTLib does not equate them. SBV now
    treats these uniformly, obviating the need for Data.SBV.String.

  * Improved smt-function definitions: You can now define polymorphic, recursive, and higher-order functions in SBV
    that will be translated to SMTLib functions, without expanding them. Polymorphic functions get monomorphised. Recursive
    functions are supported, including mutual recursion.

    NB. For higher-order functions, if the function passed (whether named or lambda defined) as the higher-order argument have
    free variables, you must create a closure. See the 'Closure' type. If they are already closed, then you can use them as is.

    See 'smtFunction' and 'smtHOFunction' for details.

### Version 11.7, 2025-05-16

  * KnuckleDragger: Add a proof of correctness for the quick-sort algorithm.

  * KnuckleDragger: Add methods 'getProofTree' and 'kdShowDepsHTML' to collect and render
    the proof as a dependency tree, unicode or as HTML. Useful for programming
    methods/tactics on top of knuckle-dragger provided facilities.

### Version 11.6, 2025-05-10

  * Make SBV compile cleanly with GHC 9.8.4. This is really as far back a GHC you should be using,
    unless you can't use anything newer.

  * KnuckleDragger:
      - Simplify and generalize inductive proofs. You can now do proofs with user-specified measure functions.
      - Tweak proof-traces to print user given hints (aids in debugging).
      - Add a proof of correctness for the binary-search algorithm.

### Version 11.5, 2025-04-25

  * Documentation updates

  * KnuckleDragger: Add support for case-splitting, trivial proofs, and other improvements.

  * KnuckleDragger: Add support for strong-induction principle over integers and lists.

### Version 11.4, 2025-03-12

  * Generalize the strong-induction principle to use lexicographic order for simultaneous
    induction over two lists.

  * Added a proof of correctness for the merge-sort algorithm using KnuckleDragger

  * More exports from Data.SBV.Internals to enable compilation of SBVPlugin.

### Version 11.3, 2025-03-10

  * Fix various haddock documentation links

  * KD: Clean-up proofs using the cases tactic

### Version 11.2, 2025-03-08

  * Renamed the all-sat partitioning function from 'partition' to 'allSatPartiton'

  * Added support for 'partition' and 'splitAt' to Data.SBV.List

  * KnuckleDragger:
      - Renamed ? to ?? (which aligns better), and added unicode equivalent of it, named ⁇
      - Added strong-induction as a proof-method, with examples for both numeric and list examples
      - Added a double-induction principle, allowing inductive proofs over two lists simultaneously
      - Added a case-splitting tactic for calculational style proofs
      - Added many other example KD proofs, for lists in particular
      - Added a proof of the (functional) insertion sort algorithm

### Version 11.1, 2025-02-21

  * Completely reworked KnuckleDragger interfaces and proof styles, adding calculational and induction
    based proof strategies. SBV can now prove many inductive theorems in this mode, where the user guides
    the SMT solver to find tricky proofs. See Documentation/SBV/Examples/KnuckleDragger directory for many
    examples demonstrating the new features.

  * Generalize support for polymorphic and higher-order functions. These are still experimental, as SMTLib's
    higher-order function support is nascent. (Version 3 of SMTLib will have proper support for such functions, which
    is not released yet.) Currently, SBV can handle polymorphic and higher-order usage of: 'reverse', 'any', 'all',
    'filter', 'map', 'foldl', 'foldr', 'zip', and 'zipWith'; all exported from the 'Data.SBV.List' module.
    These functions are supported polymorphically, and (except reverse and zip) all take a function as
    an argument. SBV firstifies these functions, and the resulting code is compatible with Z3 and CVC5.
    (Firstification might change in the future, as SMTLib gains support for more higher-order
    features itself.) Proof-support in backend solvers for higher-order functions is still quite weak,
    though KnuckleDragger makes things easier.

  * Generalize the signatures of the default project-embed implementations of the Queriable class.

  * [BACKWARDS COMPATIBILITY] Removed rarely used functions mapi, foldli, foldri from Data.SBV.List. These
    can now be defined by the user as we have proper support for fold and map using lambdas.

  * [BACKWARDS COMPATIBILITY] Removed "Data/SBV/Tools/BoundedFix.hs", and "Data/SBV/Tools/BoundedList.hs", which
    were relatively unused and are more or less obsolete with SBV's new support for sequences and recursive
    functions. If you were using these functions you could easily recreate them. Please get in touch if you
    need this old functionality.

  * [BACKWARDS COMPATIBILITY] Data.SBV no longer exports the class SatModel, which is more directed
    towards internal SBV purposes. If you need it, you can now import it from Data.SBV.Internals.

  * [BACKWARDS COMPATIBILITY] Added 'registerFunction' which comes in handy for telling SBV about functions
    that are used in query mode. This is typically not necessary as SBV will register them automatically, but
    there are certain scenarios where explicit control is needed. This function also generalizes the old
    'registerUISMTFunction', which was a special case of this function and is now removed.

  * [BACKWARDS COMPATIBILITY] The function 'registerSMTType' is renamed to 'registerType'.

  * Fix the time-out limit setting for CVC4/5. Thanks to Daniel Matichuk for reporting.

  * Fix a performance issue with nested-lambda/quantifiers. Thanks to Blake C. Rawlings for reporting and
    Jeff Young for analysis.

### Version 11.0, 2024-11-06

  * [BACKWARDS COMPATIBILITY] SBV now handles arrays in a much more uniform way, unifying
    their use with all the other symbolic types. This required some back-wards compatibility
    changes, mostly around replacing calls to newArray with sArray. I expect there to be
    no semantic changes, only syntactic ones. Please do get in touch if you have trouble
    porting your old code using arrays to the new API.

  * Turn on support for floats and uninterpreted sorts/functions in Bitwuzla.

  * Add Data.SBV.Tools.KnuckleDragger, inspired by and modeled after Philip Zucker's tool
    (https://github.com/philzook58/knuckledragger) by the same name.

  * Added several KnuckleDragger proof examples, see Documentation.SBV.Examples.KnuckleDragger modules.
    Amongst the proofs are the irrationality of square-root of 2, several list lemmas, and a few
    inductive proofs over naturals, amongst others.

  * Add sDivides, which takes a concrete integer and a (possibly symbolic), and returns sTrue
    if the first argument divides the second. It is essentially equivalent to @a `sMod` n .== 0`,
    but it translates to the built-in divisibility predicate in SMTLib, which (might) perform better.
    Note that the @n@ argument is concrete, and must be > 0.

  * Clarified SSet, SList, and SArray: keys/contents: In SMTLib, the semantics of these containers
    use object-equality. In Haskell, they use instances of the Eq class. Usually this is just fine,
    except when it isn't: Floats! Since NaN /= NaN, and +0 is distinguished from -0, what holds
    in Haskell doesn't in the SMTLib logic. So, we define the semantics of equality to follow
    the SMTLib semantics. If you are not using floats, then this doesn't matter. If you do, bear
    in mind that the values will be treated with object equality; which (honestly) is easier to understand.

  * SBV now prints the elements of uninterpreted sorts more simply for z3. Previously, we simply used the
    name z3 produced, which looked like @T!val!i@ for the uninterpreted type @T@, we know convert it to @T_i@.

  * Added Documentation/SBV/Examples/Puzzles/DieHard.hs, which solves the die-hard jug-water problem using
    a BMC style search.

  * [BACKWARDS COMPATIBILITY] Changed the signature of the functions bmc (and bmcWith), induct (and inductWith)
    functions, so they take the transition as a relation, instead of a function returning multiple values. This
    generalizes the use cases, and it is easy to translate from existing applications. Simply change your old
    'State -> [State]' function to 'State -> State -> SBool', which can be achieved by
    'newTrans s1 s2 = s2 `sElem` oldTrans s1', though you probably want to code this in a more readable way
    depending on the actual transition relation you want to model. Furthermore, the function bmc is now
    split into two bmcRefute and bmcCover, to indicate use cases more clearly.

  * [BACKWARDS COMPATIBILITY] Removed the Fresh class, which was used as a proxy for the Queriable class as
    an easier to instantiate version. The extra functionality unfortunately made writing custom Queriable
    instances harder, and it is usually not harder to write Queriable in the first place.
    If you were using the Fresh class, instead define Queriable, the definition should be fairly
    simple. Please contact if you have difficulty using the Queriable interface.

### Version 10.12, 2024-08-11

  * Fix a few custom-floating-point format conversion bugs. Thanks to Sirui Lu for the patch.

  * Add a few OVERLAPPABLE pragmas to generic Queriable instances to make them easily overridable by
    user programs. Thanks to Marco Zocca for reporting.

  * Add signedMulOverflow, which checks whether multiplication of two signed-bitvectors can overflow.
    SBV already had a method (bvMulO) that served this purpose, translating to the corresponding predicate
    in SMTLib. Unfortunately not all solvers support this predicate efficiently. In particular, as of Aug 2024,
    bitwuzla has a performant checker for this overflow, but z3 does not. In case you cannot use bitwuzla for
    some reason, you might want to use the new signedMulOverflow function for better performance.

### Version 10.11, 2024-07-26

  * Add Documentation.SBV.Examples.Puzzles.Tower module, solving the visible towers puzzle.

  * Fix several representation bugs related to arbitrary-precision floats. Thanks to Sirui
    Lu for the reports and patches.

  * Removed the generic Num a => Num (SBV a) instance. When used at a non-standard type, this
    created type-checking but invalid SBV programs. See https://github.com/LeventErkok/sbv/issues/706
    for details.

  * Add functions optLexicographic, optLexicographicWith, optPareto, optParetoWith, optIndependent, optIndependentWith
    which makes using optimization functions easier. These are simple wrappers over the existing optimization routines,
    simplifying their interface.

  * Change how optimization results are presented when the underlying metric space is different from the type
    being optimized. As noted in https://github.com/LeventErkok/sbv/issues/716, the format SBV used was confusing.
    We now be more explicit, and print the original value in its own right, along with the metric-space value.
    Thanks to Andrew Anderson for reporting.

### Version 10.10, 2024-05-11

  * Add EqSymbolic, OrdSymbolic and Mergeable instances for NonEmpty type

  * Better handling of spawned processes, avoiding zombies. Thanks to Sirui Lu for the patch.

### Version 10.9, 2024-04-05

  * Fix printing of floats to be more consistent, using lowercase letters

### Version 10.8, 2024-04-05

  * Increase the number of digits used in printing floats in decimal base, which leads to
    better output in most cases.

### Version 10.7, 2024-03-23

  * Fix SMTDefinable instances for functions of arity 8-12. Thanks to Nick Lewchenko for the patch.

### Version 10.6, 2024-03-16

  * Added Data.SBV.Tools.BVOptimize module, which implements a custom optimizer for unsigned bit-vector
    values. See 'minBV' and 'maxBV' methods. These algorithms use the incremental solver instead of
    the optimizer engines, and they can be more performant in certain cases. (For instance, z3's
    optimization engine isn't incremental, which makes it perform poorly on certain BV-optimization
    problems.) These algorithms scan the bits from most to least significant bit, and individually
    set/unset them in an incremental fashion to optimize quickly.

  * SBV web-page is no longer maintained. The info is put into the README.md instead.

### Version 10.5, 2024-02-20

  * Export svFloatingPointAsSWord through Data.SBV.Internals

  * crackNum: if verbose, alert the user if surface value of a NaN doesn't match its calculated value
    due to the redundancy in NaN representations.

### Version 10.4, 2024-02-15

  * Before issuing a get-value, make sure there are no outstanding assert calls.
    See: https://github.com/LeventErkok/sbv/issues/682 for details.

  * crackNum mode now displays the surface form of NaNs more faithfully, if provided
    with the input string. This functionality is used by the crackNum executable.

### Version 10.3, 2024-01-05

  * Clean-up GHC extensions required in the cabal file, and changes required to compile cleanly with GHC 9.8 series.

  * Added 'partition', which allows for partitioning all-sat search spaces when models are generated.

  * Added 'sSetBitTo', variant of 'setBitTo', but allows symbolic indexes.

  * Added 'uninterpretWithArgs', which allows for user given argument names for uninterpreted functions. These
    names come in handy when displaying models of uninterpreted functions.

  * Added `Documentation.SBV.Examples.Misc.ProgramPaths`, showing an example use of all-sat partitioning.

  * Added `Documentation.SBV.Examples.BitPrecise.PEXT_PDEP`, modeling x86 instructions PDEP and PEXT.

  * Added `Documentation.SBV.Examples.Puzzles.Newspaper`, another puzzle example.

  * Added `Documentation.SBV.Examples.ProofTools.AddHorn`, demonstrating the use of the horn-clause solver for
    invariant generation.

  * Add 'sbv2smt', which renders the given sbv definition as an SMTLib definition. Mainly useful for debugging purposes.
    It can render both ground definitions and functions, and the latter can be handy in producing SMTLib functions to
    be used in other settings.

  * Add support for OpenSMT from Università della Svizzera italiana https://verify.inf.usi.ch/opensmt

  * Fix a bug in bit-vector rotation that manifested itself in small-bv sizes. Thanks to Sirui Lu for reporting.

  * [BACKWARDS COMPATIBILITY] Change the overflow detection API to match the new SMTLib predicates. These predicates
    do not distinguish between over/underflow, so strictly speaking the new API is less powerful than the old one. However,
    we choose to follow SMTLib here for portability purposes. If you need separate overflow/underflow checking you can
    use the encodings from earlier implementations, please get in touch if this proves problematic.

  * [BACKWARDS COMPATIBILITY] Dropped hasSize, which checked cardinality of sets. This call hasn't been supported by
    z3 for some time, and its uses were thus limited, and behavior was problematic even when supported due to finiteness
    issues.

  * Removed a few examples, which were causing regression failures with changes in z3. These are trickier examples, and
    new releases of z3 had varying performance issues, making them not suitable regression and documentation purposes. In
    particular, 'Documentation.SBV.Examples.Existentials.CRCPolynomial', 'Documentation.SBV.Examples.Lists.Nested', and
    'Documentation.SBV.Examples.BitPrecise.MultMask' were removed.

  * SBV now keeps track of contexts, thus avoiding rare (but unsound) cases of incorrect API usage where contexts
    are mixed. We now issue a run-time error. See https://github.com/LeventErkok/sbv/issues/71 for details.

  * Improve the getFunction signature, to return more detailed info on the produced SMT functions, including the parse-tree.

  * SBV now tracks whether a declared uninterpreted function is curried or not. This helps in more precise printing of
    satisfying models with uninterpreted functions. (Previously all UI functions were displayed as if they were curried.)

### Version 10.2, 2023-06-09

  * Improve HLint pragmas. Thanks to George Thomas for the patch.

  * Added an implementation of the Prince encryption algorithm. See Documentation/SBV/Examples/Crypto/Prince.hs.

  * Added on-the-fly decryption mode for AES. See Documentation/SBV/Examples/Crypto/AES.hs for details.

  * Added functions `sEDivMod`, `sEDiv`, and `sEMod` which perform euclidian division over symbolic integers.

  * Added 'Data.SBV.Tools.NaturalInduction' which provides a proof method to perform induction over natural numbers. See the functions 'inductNat' and 'inductNatWith'.

### Version 10.1, 2023-04-14

  * [BACKWARDS COMPATIBILITY] SBV now handles quantifiers in a much more disciplined way. All of the previous
    ways of creating quantified variables (i.e., the functions sbvForall, sbvExists, universal, existential) are
    removed. Instead, we can now express quantifiers in a much straightforward way, by passing them to
    'constrain' directly. A simple example is:

        constrain $ \(Forall x) (Exists y) -> y .> (x :: SInteger)

    You can nest quantifiers as you wish, and the quantified parameters can be of arbitrary symbolic type.
    Additionally, you can convert such a quantified formula to a regular boolean, via a call to 'quantifiedBool'
    function, essentially performing quantifier elimination:

        other_condition .&& quantifiedBool (\(Forall x) (Exists y) -> y .> (x :: SInteger))

    Or you can prove/sat quantified formulas directly:

        prove $ \(Forall x) (Exists y) -> y .> (x :: SInteger)

    This facility makes quantifiers part of the regular SBV language, allowing them to be mixed/matched with all
    your other symbolic computations.

    SBV also supports the constructors ExistsUnique to create unique existentials, in addition to
    ForallN and ExistsN for creating multiple variables at the same time.

    The new function skolemize can be used to skolemize quantified formulas: The skolemized version of a
    formula has no existential (replaced by uninterpreted functions), and is equisatisfiable to the original.

    See the following files demonstrating reasoning with quantifiers:

       * Documentation/SBV/Examples/Puzzles/Birthday.hs
       * Documentation/SBV/Examples/Puzzles/KnightsAndKnaves.hs
       * Documentation/SBV/Examples/Puzzles/Rabbits.hs
       * Documentation/SBV/Examples/Misc/FirstOrderLogic.hs

  * You can now define new functions in the generated SMTLib output, via an smtFunction call. Typically, we simply
    unroll all definitions, but there are certain cases where we would like the functions
    remain intact in the output. This is especially true of recursive functions, where the termination would
    depend on a symbolic variable, which cannot be symbolically-simulated. By translating these to SMTLib
    functions, we can now handle such definitions. Note that such definitions will no longer be constant-folded
    on the Haskell side, and each call will induce a call in the solver instead. The new method smtFunction
    can handle both recursive and non-recursive functions. See "Documentation/SBV/Examples/Misc/Definitions.hs"
    for examples.

  * Added new SList functions: map, mapi, foldl, foldr, foldli, foldri, zip, zipWith, filter, all, any.
    Note that these work on arbitrary--but finite--length lists, with all terminating elements, per
    usual SBV interpretation. These functions map to the underlying solver's fold and map functions,
    via lambda-abstractions. Note that the SMT engines remain incomplete with respect to sequence
    theories. (That is, any property that requires induction for its proof will cause unknown
    answers, or will not terminate.) However, basic properties, especially when the solver can determine the
    shape of the sequence arguments (i.e., number of elements), should go through.

  * New function 'lambdaAsArray' allows creation of array values out of lambda-expressions. See
    "Documentation/SBV/Examples/Misc/LambdaArray.hs" for an example use. This adds expressive power,
    as we can now specify arrays with index dependent contents much more easily.

  * Added support for abduct-generation, as supported by CVC5. See "Documentation/SBV/Examples/Queries/Abducts.hs"
    for a basic example.

  * Added support for special-relations. You can now check if a relation is partial, linear, tree,
    or piecewise-linear orders in SBV. (Or you can constrain relations to satisfy the corresponding laws, thus
    creating relations with these properties.) Additionally, you can create transitive-closures of relations.
    See Documentation/SBV/Examples/Misc/FirstOrderLogic.hs for several examples.

  * [BACKWARDS COMPATIBILITY] The signature of Data.SBV.List's concat has changed. In previous releases
    this was a synonym for appending two lists, now it takes a list-of-lists and flattens it, matching the
    Haskell list function with the same name.

  * [BACKWARDS COMPATIBILITY] The function addAxiom is removed. Instead use quantified-constraints, as described
    above.

  * [BACKWARDS COMPATIBILITY] Renamed the Uninterpreted class to SMTDefinable, since its task has changed, handling
    both kinds of definitions. Unless you were referring to the name Uninterpreted in your code, this should not
    impact you. Otherwise, simply rename it to SMTDefinable.

  * [BACKWARDS COMPATIBILITY] The configuration variable 'allowQuantifiedQueries' is removed. It is no
    longer relevant with our new quantification strategy described above.

  * [BACKWARDS COMPATIBILITY] The function 'isVacuous' is renamed to 'isVacuousProof' (and 'isVacuousWith'
    became 'isVacuousProofWith') to better reflect this function applies to checking vacuity in a proof context.

  * [BACKWARDS COMPATIBILITY] Satisfiability and proof checks are now put in different classes, instead of sharing
    the same class. This should not have any impact on user-level code, unless you were building libraries
    on top of SBV. See the 'ProvableM' and 'SatisfiableM' classes.

  * [BACKWARDS COMPATIBILITY] Renamed 'Goal' to 'ConstraintSet' which is more indicative of its purpose. A set
    of constraints can be satisfied, but proving them does not make sense. The name goal, however, suggested
    something we can prove.

  * [BACKWARDS COMPATIBILITY] SBV is now more lenient in returning function-interpretations, returning the SMTLib
    string in complicated cases in case of bailing out. Note that we still don't support complicated function
    values in allSat calls, as there's no way to reject existing interpretations. Consequently, the
    parameter 'satTrackUFs' is renamed to 'allSatTrackUFs' to better capture its new role.

  * Addressed an issue on Windows where solver synchronization fails due to unmapped diagnostic-challenge.
    (See issue #644 for details.) Thanks to Ryan Scott for reporting and helping with debugging.

  * Add missing Arbitrary instances for WordN and IntN types, enabling quickcheck on these types.

  * Rewrote some of the older examples to use more modern SBV idioms.

  * Changes needed to compile with upcoming GHC 9.6. Thanks to Lars Kuhtz and Ryan Scott for several patches.

### Version 9.2, 2023-1-16

  * Handle uninterpreted sorts better, avoiding kind-registration issue.
    See #634 for details. Thanks to Nick Lewchenko for the report.

### Version 9.1, 2023-01-09

  * CVC5: Add support for algebraic reals in CVC5 models

  * Export more solvers from Trans/Dynamic interfaces. Thanks to Ryan Scott for the patch.

### Version 9.0, 2022-04-27

  * Changes required to compile cleanly with GHC 9.2 series.

  * In future versions, GHC will make `forall` a reserved word, which will create a conflict with SBV's use of the same.
    To accommodate for these changes and to be consistent, following identifiers were renamed:

       - `forall`   --> `sbvForall`
       - `forall_`  --> `sbvForall_`
       - `exists`   --> `sbvExists`
       - `exists_`  --> `sbvExists_`
       - `forAll`   --> `universal`
       - `forAll_`  --> `universal_`
       - `forSome`  --> `existential`
       - `forSome_` --> `existential_`

   * Add support for `reverse` on symbolic lists and strings. Note that this definition uses a recursive function
     declaration in SMTLib, so any proof involving inductive reasoning will likely not-terminate. However, it
     should be usable at ground-level and for simpler non-inductive properties. Of course, as SMT-solvers mature
     this can change in the future.

   * Changed the String/List versions of `.++/.!!` to directly use the names `++/!!`. Since these modules
     are intended to be used qualified only, there's no reason to add the dots.

   * Added function `addSMTDefinition`, which allows users to give direct definitions of SMTLib functions. This
     is useful for defining recursive functions that are not symbolically terminating.

   * Added `Documentation.SBV.Examples.Lists.CountOutAndTransfer` example, proving that the so-called
     coating card trick works correctly.

   * Added `Documentation.SBV.Examples.Puzzles.Jugs` example, solving the water-jug transfer puzzle.

   * Added `Documentation.SBV.Examples.Puzzles.AOC_2021_24` example, showing how to model an EDSL in SBV,
     solving the advent-of-code, 2021, day 24 problem.

   * Added `Documentation.SBV.Examples.Puzzles.Drinker` example, proving the famous Drinker paradox of
     Raymond Smullyan.

   * Added concrete type instances of Mergeable class.

   * Fixed a bug in the implementation of the concrete-path for sPopCount

   * Added complement, power, and difference operators for regular expressions. Also added `everything`, `nothing`,
     `anyChar` as new recognizers.

   * Fixed the semantics of `All` regular expressions to recognize all-strings, and added `AllChar` as a
     new regular-expression constructor to match any single regular expression. Thanks to Matt Torrence for
     the patch.

   * Fixed a bug in the concrete implementation of bit-vector join, which didn't handle signed quantities
     correctly. Thanks to Sirui Lu for the report and test cases.

### Version 8.17, 2021-10-25

  * SBV now supports cvc5; the latest incarnation of CVC. See https://github.com/cvc5/cvc5
    for details.

  * SBV now supports bitwuzla; the latest incarnation of Boolector. See https://bitwuzla.github.io
    for details.

  * Fixed handling of CRational values in constant folding, which was missing a case.
    Thanks to Jaro Reinders for reporting.

  * Fixed calls to distinct for floating-point values, causing SBV to throw an exception.

  * Add missing instances of SatModel for Char and String. Thanks to eax- on github
    for the contribution.

  * Add support for symbolic comparison of regular expressions.

  * Export svToSV from Data.SBV.Dynamic. Thanks to Matt Parker for the PR.

### Version 8.16, 2021-08-18

  * Put extra annotations on data-type constructors, which makes
    SBV generate problems that z3 can parse more easily. Thanks to
    Greg Sullivan for reporting the issue in the first place.

### Version 8.15, 2021-05-30

  * Remove support for SFunArray abstraction. Turns out that the caching
    mechanisms SBV used for SFunArray weren't entirely safe, and the code
    has become unmaintainable over-time. Instead you should simply use
    SArray, which has the exact same API. Thanks to frenchFrog42 on
    github for reporting some of the problems.

  * Fix the cmd line params for invocations of Boolector. You need
    Boolector 3.2.2 to work with this version of SBV.

  * NB. Recent releases of z3 no longer support optimization of real-valued
    goals in the presence of strict inequalities, i.e., .>, .<, and ./= operators.
    So, you might get a bogus result if you are using optimization with
    SReal parameters that have strict inequalities. See https://github.com/Z3Prover/z3/issues/5314
    for details. There is not much SBV can do to prevent these, unfortunately,
    as z3 optimization engine goals seem to have changed. Note that use of
    non-strict inequalities (i.e., .>=, .<=) should be fine. Also, this
    only impacts the optimize calls: regular sat/prove invocations are not
    impacted.

### Version 8.14, 2021-03-29

  * Improve the fast all-sat algorithm to also support uninterpreted values.

  * Generalize svTestBit to work on floats, returning the respecting bit in the
    representation of the float.

  * Fixes to crack-num facility of how we display floats in detail.

### Version 8.13, 2021-03-21

  * Generalized floating point: Add support for brain-floats, with
    type `SFPBFloat`, which has 8-bits of exponent and 8-bits of
    significand. This format is affectionately called "brain-float"
    because it's often used in modeling neural networks machine-learning
    applications, offering a wider-range than IEEE's half-float, at the
    expense of reduced precision. It has 8-exponent bits and 8-significand
    bits, including the hidden bit.

  * Add support for SRational type, rational values built out of the ratio
    of two integers. Use the module "Data.SBV.Rational", which exports the
    constructor .% to build rationals. Note that you cannot take numerator
    and denominator of rationals apart, since SMTLib has no way of storing
    the rational in a canonical way. Otherwise, symbolic rationals follow
    the same rules as Haskell's Rational type.

  * SBV now implements a faster allSat algorithm, which applies in most common
    use cases. (Essentially, when there are no uninterpreted values or sorts present.)
    The new algorithm has been measured to be at least an order of magnitude
    faster or more in common cases as it splits the search space into disjoint
    models, reducing the burden of accumulated lemmas over multiple calls. (See
    https://z3prover.github.io/papers/programmingz3.html#sec-blocking-evaluations
    for details.)

### Version 8.12, 2021-03-09

  * Fix a bug in crackNum for unsigned-integer values, which incorrectly
    showed a negation sign for values with msb set to 1.

### Version 8.11, 2021-03-09

  * SBV now supports floating-point numbers with arbitrary exponent and
    significand sizes. The type is `SFloatingPoint eb sb`, where `eb`
    and `sb` are type-level naturals. In particular, SBV can now reason about
    half-floats, which are used much more frequently in ML applications. Through
    the LibBF binding, you can also use these concretely, so if you have a use
    case for computing with floats, you can use SBV as a vehicle for doing so.
    The exponent/significand sizes are limited to those supported by the LibBF
    bindings, though the allowed range is rather large and should not be a limitation
    in practice. (In particular, you'll most likely run out of memory before you
    hit precision limits!)

  * We now support a separate `crackNum` parameter in model display. If set to True
    (default is False), SBV will display numeric values of bounded integers, words,
    and all floats (SDouble, SFloat, and the new SFloatingPoint) in models in detail,
    showing how they are laid out in memory. Numbers follow the usual 2's-complement
    notation if they are signed, bit-vectors if they are not signed, and the floats
    follow the usual IEEE754 binary layout rules. Similarly, there's now a function
    crack :: SBV a -> String that does the same for non-model printing contexts.

  * Changed the isNonModelVar config param to take a String (instead of Text).
    Simplifies programming.

  * Changes to make SBV compile with GHC9.0. Thanks to Ryan Scott for the patch.

### Version 8.10, 2021-02-13

  * Add "Documentation/SBV/Examples/Misc/NestedArray.hs" to demonstrate how
    to model multi-dimensional arrays in SBV.

  * Add "Documentation/SBV/Examples/Puzzles/Murder.hs" as another puzzle example.

  * Performance updates: Thanks to Jeff Young, SBV now uses better underlying
    data structures, performing better for heavy use-case scenarios.

  * SBV now tracks constants more closely in query mode, providing more support
    for constant arrays in a seamless way. (See #574 for details.)

  * Pop-calls are now supported for Yices and Boolector. (#577)

  * Changes required to make SBV work with latest version of z3 regarding
    String and Characters, which now allow for unicode characters. This required
    renaming of certain recognizers in 'Data.SBV.Char' to restrict them to the
    Latin1 subset. Otherwise, the changes should be transparent to the end user.
    Please report any issues you might run into when you use SChar and SString types.

### Version 8.9, 2020-10-28

  * Rename 'sbvAvailableSolvers' to 'getAvailableSolvers'.

  * Use SMTLib's int2bv if supported by the backend solver. If not, we still
    do a manual translation. (CVC4 and z3 support it natively, Yices and
    MathSAT does not, for which we do the manual translation. ABC and dReal
    doesn't support the conversion at all, since former doesn't support integers
    and the latter doesn't support bit-vectors.) Thanks to Martin Lundfall
    for the initial pull request.

  * Add `sym` as a synonym for `uninterpret`. This allows us to write expressions
    of the form `sat $ sym "a" - sym "b" .== (0::SInteger)`, without resorting to lambda
    expressions or having to explicitly be in the Symbolic monad.

  * Added missing instances for overflow-checking arithmetic of arbitrary
    sized signed and unsigned bitvectors.

  * In a sat (or allSat) call, also return the values of the uninterpreted values, along with
    all the explicitly named inputs. Strictly speaking, this is backwards-incompatible,
    but it the new behavior is consistent with how we handle uninterpreted values in general.

  * Improve SMTLib logic-detection code to use generics.

### Version 8.8, 2020-09-04

  * Reworked uninterpreted sorts. Added new function `mkUninterpretedSort` to make
    declaration of completely uninterpreted sorts easier. In particular, we now
    automatically introduce the symbolic variant of the type (by prefixing the
    underlying type with `S`) so it becomes automatically available, both for uninterpreted
    sorts and enumerations. In the latter case, we also automatically introduce the value `sX`
    for each enumeration constant `X`, defined to be precisely `literal X`.

  * Handle incremental mode table-declarations that depend on freshly declared variables. Thanks
    to Gergő Érdi for reporting.

  * Fix a soundness bug in SFunArray caching. Thanks to Gergő Érdi for reporting. See
    https://github.com/LeventErkok/sbv/issues/541 for details.

  * Add support for the dReal solver, and introduce the notion of delta-satisfiability,
    where you can now check properties to be satisfiable against delta-perturbations.
    See "Documentation.SBV.Examples.DeltaSat.DeltaSat" for a basic example.

  * Add "extraArgs" parameter to SMTConfig to simplify passing extra command line
    arguments to the solver.

  * Add a method

        sListArray :: (HasKind a, SymVal b) => b -> [(SBV a, SBV b)] -> array a b

    to the `SymArray` class, which allows for creation of arrays from lists of constant or
    symbolic lists of pairs. The first argument is the value to use for uninitialized entries.
    Note that the initializer must be a known constant, i.e., it cannot be symbolic. Latter
    elements of the list will overwrite the earlier ones, if there are repeated keys.

  * Thanks to Jan Hrcek, a whole bunch of typos were fixed in the documentation and
    the source code. Much appreciated!

### Version 8.7, 2020-06-30

  * Add support for concurrent versions of solvers for query problems. Similar to
    `satWithAny`, `proveWithAny` etc., except when we have queries. Thanks to Jeffrey Young
    for the idea and the implementation.

  * Add "Documentation.SBV.Examples.Misc.Newtypes", demonstrating how to use newtypes
    over existing symbolic types as symbolic quantities themselves. Thanks to Curran McConnell
    for the example.

  * Added new predicate `sNotElem`, negating `sElem`.

  * Added new predicate `distinctExcept`. This is same as `distinct`
    except you can also provide an ignore list. The elements in
    the first list will be checked to be distinct from each other,
    or belong to the second list. This is good for writing constraints
    that either require a default value or if picked be different
    from each other for a set of variables. This sort of constraint
    can be coded in user space, but SBV generates efficient code
    instead of the obvious quadratic number of constraints.

  * Add function 'algRealToRational' that can convert an algebraic-real
    to a Haskell rational. We get an either value: If the algebraic real
    is exact, then it returns a 'Left' value that represents the value
    precisely. Otherwise, it returns a 'Right' value, which is only
    an approximation. Note: Setting 'printRealPrec' in SMTConfig
    to a higher value will increase the precision at the cost of more
    computation by the SMT solver.

  * Removed the 'SMTValue' class. It's functionality was not really
    needed. If you ever used this class, removing it from your
    type signatures should fix the issue. (You might have to
    add SymVal constraint if you did not already have it.) Please
    get in touch if you used this class in some cunning way and you
    need its functionality back.

  * Reworked SBVBenchSuite api, Phase 1 of BenchSuite completed.

  * Add support for addAxiom command to work in the interactive mode.
    Thanks to Martin Lundfall for the feedback.

  * Fixed `proveWithAny` and `satWithAny` functions so they properly
    kill the solvers that did not terminate first. Previously, they
    became zombies if they didn't end up quickly. Thanks to
    Robert Dockins for the investigation and the fix.

  * Fixed a bug where resetAssertions call was forgetting to restore the
    array and table contexts. Thanks to Martin Lundfall for reporting.

### Version 8.6, 2020-02-08

  * Fix typo in error message. Thanks to Oliver Charles
    for the patch.

  * Fix parsing of sequence counter-examples to accommodate
    recent changes in z3.

  * Add missing exports related to N-bit words. Thanks to
    Markus Barenhoff for the patch.

  * Generalized code-generation functions to accept a function
    with an arbitrary return type, which was previously just unit.
    This allows for complicated code-generation scenarios where
    one code-gen run can produce input to the next.

  * Scalability improvements for internal data structures. Thanks
    to Brian Huffman for the patch.

  * Add interpolation support for Z3, following changes to that
    solver. Note that SBV now supports two different APIs for
    interpolation extraction, one for Z3 and the other for
    MathSAT. This is unfortunate, but necessary since interpolant
    extraction isn't quite standardized amongst solvers and
    MathSAT and Z3 use sufficiently different calling mechanisms
    to warrant their own calls. See 'Documentation.SBV.Examples.Queries.Interpolants'
    for examples that illustrate both cases.

  * Add a new argument to `displayModels` function to allow rearranging
    of the results in an 'allSat` call. Strictly speaking this is
    a backwards breaking change, but substituting `id` for the
    new argument gives you old functionality, so easy to work-around.


### Version 8.5, 2019-10-16

  * Changes to compile with GHC 8.8. Thanks to Oliver Charles
    for the patch.

  * Minor fix to how kinds are shown for non-standard sizes.

  * Thanks to Jeffrey Young, SBV now has a performance benchmark
    test-suite. The framework still new, but should help
    in the long run to make sure SBV performance doesn't regress
    on its test-suite, and by extension in general usage.

### Version 8.4, 2019-08-31

  * SBV now supports arbitrary-size bit-vectors, i.e.,
    SWord 17, SInt 9, SWord 128 etc. These work like any
    other bit-vector, using the `DataKinds` feature of
    GHC. Thanks to Ben Blaxill for the idea and the initial
    implementation. Note that SBV still supports the traditional
    fixed-size bit-vectors, SInt8, SWord16 etc. Support for
    these will not be removed; so existing programs will
    continue to work.

  * To convert between arbitrary sized bit-vectors and
    the old style equivalents, use `fromSized` and `toSized`
    functions. The behavior is controlled with a closed
    type-family so you will get a (hopefully not too
    horrendous) type error message if you try to convert,
    say, a SInt16 to SInt 22; or vice versa.

  * Added arbitrary-sized bit vector operations: extraction,
    extension, and joining; these use proxy arguments to
    determine precise size info, and are much better suited
    for type safety. Consequently, removed the Splittable
    class which provided similar operations but only on
    predefined types. There is a new class called ByteConverter
    to convert to-and-from bytes for suitable bit-vector
    sizes up to 512.

  * Tuple construction functions are given new types to strengthen
    type checking. Previously the tuple argument was ignored,
    causing things to be marked as tuples when they actually
    cannot be. (NB. The system was always type-safe, it just
    didn't produce helpful type-error messages before.)

  * Model validator: In the presence of universally quantified
    variables, SBV used to refuse to validate given models. This
    is the right thing to do since we would have to validate
    the model for all possible values of all the universally
    quantified variables. Obviously this is not useful. Instead,
    SBV now simply assumes any universally quantified variable
    is zero during model validation. This severely limits the
    validation result, but it is better than nothing. (In the
    verbose mode, a message to this effect will be printed.)

  * Model validator: SBV can now validate models returned from
    the backend solver for regular-expression match problems.
    We also constant fold matches against constant strings without
    calling the solver at all, less useful perhaps but more inline
    with the general SBV methodology.

  * Add implementation of SHA-2 family of functions as an example
    algorithm.  These are good for code-generation purposes as
    opposed to actual verification tasks as it is hard to state
    any properties of these algorithms. But the SBV generated
    code can be quite useful in other development and verification
    environments. See 'Documentation.SBV.Examples.Crypto.SHA' for
    details.

  * Add 'cgShowU8UsingHex function, which controls if we print unsigned-8 bit
    values in code generation driver code in hex or not. Previously we were
    using decimal, but in crypto code hex is always better. Default is 'False'
    to keep backwards compatibility.

  * Add `sObserve` from: `SymWord a => String -> SBV a -> Symbolic ()` which
    comes in handy in symbolic contexts, especially with quick-check uses.

  * Ramped up travis-appveyor build infrastructure. However, we no
    longer test on the CI, since build-times are prohibitively long
    and myriad issues cause instability. If you can help out regarding
    testing on CI, please reach out!

### Version 8.3, 2019-06-08

  * Increment base dependency to 4.11.

  * Add support for `Data.Set.hasSize`.

  * Add `supportsFP` to CVC4 capabilities list. (#469)

  * Fix a glitch in allSat computations that incorrectly
    used values of internal variables in model construction.

  * SBV now directly uses the new `seq.nth` function from z3
    for sequence element access, instead of implementing it
    internally.

### Version 8.2, 2019-04-07

  * Fixed minor issue with getting observables in quantified contexts.

  * Simplify data-type constructor usage and accessor formats. See
    http://github.com/Z3Prover/z3/issues/2135 for a discussion.

  * Add support for model validation in optimization problems. Use the
    config parameter: `optimizeValidateConstraints`. Default: False. This
    feature nicely complements the `validateModel` option, which works
    for `sat` and `prove` calls. Note that when we validate the model
    for an optimization problem, we only make sure that the given result
    satisfies the constraints not that it is minimum (or maximum) such
    model. (And hence the new configuration variable.) Validating optimality
    is beyond the scope of SBV.

### Version 8.1, 2019-03-09

  * Added support for `SEither` and `SMaybe` types: symbolic sums and symbolic
    optional values. These can be accessed by importing `Data.SBV.Either` and
    `Data.SBV.Maybe` respectively. They translate to SMTLib's data-type syntax,
    and thus require a solver capable of handling datatypes. (Currently z3 and
    cvc4 are the only solvers that do.) All the typical introduction and
    elimination functions are provided, and these types integrate with all
    other symbolic types. (So you can have a list of SMaybe of SEither
    values, or at any nesting level.) Thanks to Joel Burget for the initial
    implementation of this idea and his contributions.

  * Added support for symbolic sets. The API closely follows that of `Data.Set`
    of Haskell, with some major differences: Symbolic sets can be co-finite.
    (That is, we can represent not only finite sets, but also sets whose complements
    are finite.) The distinction shows up in the `complement` operation, which
    is not supported in Haskell. All SBV sets can be complemented. On the flip
    side, SBV sets do not support a size operation (as they can be infinite),
    nor they can be converted to lists. See 'Data.SBV.Set' for the API documentation
    and "Documentation/SBV/Examples/Misc/SetAlgebra.hs" for an example that proves
    many familiar set properties.

  * SBV models now contain values for uninterpreted functions. This was a long
    requested feature, but there was no previous support since SMTLib does not
    have a standard way of querying such values. We now support this for z3 and
    cvc4: Note that SBV tries its best to interpret the output from these
    solvers, but it may give up if the response is too complicated (or something
    I haven't seen before!) due to non-standard format. Barring these details,
    the calls to `sat` now include function models, and you can also get them
    via `getFunction` in a query.

    For an example use case demonstrating how to use UF-models to synthesize a
    simple multiplier, see "Documentation/SBV/Examples/Uninterpreted/Multiply.hs".

  * SBV now comes with a model validator. In a 'sat', 'prove', or 'allSat' call,
    you can pass the configuration parameter 'z3{validateModel = True}' (or whichever
    solver you're using), and z3 will attempt to validate the returned model
    from the solver. Note that validation only works if there are no uninterpreted
    kinds of functions, and also in quantifier-free problems only. Please report
    your experiences, as there's room for improvement in validation, always!

  * [BACKWARDS COMPATIBILITY] The `allSat` function is similarly modified to
    return uninterpreted-function models. There are a few technical restrictions,
    however: Only the values of uninterpreted functions without any uninterpreted
    arguments will participate in `allSat` computation. (For instance,
    `uninterpret "f" :: SInteger -> SInteger` is OK, but
    `uninterpret "f" :: MyType -> SInteger` is not, where `MyType` itself
    is uninterpreted.) The reason for this is again there is no SMTLib way of
    reflecting uninterpreted model values back into the solver. This restriction
    should not cause much trouble in practice, but do get in touch if it is a
    use-case for you.

  * Added configuration option `allSatPrintAlong`. If set to True, calls to
    allSat will print their models as they are found. The default is False.

  * Added configuration parameter `satTrackUFs` (defaulting to True) to control
    if SBV should try to extract models for uninterpreted functions. In theory,
    this should always be True, but for most practical problems we typically
    don't care about the function values itself but that it exists. Set to 'False'
    if this is the case for your problem. Note that this setting is also respected
    in 'allSat' calls.

  * Added function `registerUISMTFunction`, which can be used to directly register uninterpreted
    functions. This is typically not necessary as uses of UI-functions do register them
    automatically, but it can come in handy in certain scenarios where there are no
    constraints on a UI-function other than its existence.

  * Added `Data.SBV.Tools.WeakestPreconditions` module, which provides a toy imperative
    language and an engine for checking partial and total correctness of imperative programs.
    It uses Dijkstra's weakest preconditions methodology to establish correctness claims.
    Loop invariants are required and must be supplied by the user. For total correctness,
    user must also provide termination measure functions. However, if desired, these can
    be skipped (by passing 'Nothing'), in which case partial correctness will be proven.
    Checking input parameters for no-change is supported via stability checks. For example
    use cases, see the `Documentation.SBV.Examples.WeakestPreconditions` directory.

  * Added functions `elem`/`notElem` to `Data.SBV.List`.

  * Added `snoc` (appending a single element at the end) to `Data.SBV.List` and `Data.SBV.String`.

  * Rework the 'Queriable' class to allow projection/embedding pairs. Also
    added a new 'Fresh' class, which is more usable in simpler scenarios
    where the default projection/embedding definitions are suitable.

  * Added strong-equality (.===) and inequality (./==) to the 'EqSymbolic' class. This
    method is equivalent to the usual (.==) and (./=) for all types except 'SFloat' and
    'SDouble'. For the floating types, it is object equality, that is 'NaN .=== Nan'
    and '0 ./== -0'. Use the regular equality for float/double's as they follow the
    IEEE754 rules, but occasionally we need to express object equality in a polymorphic
    way. Essentially this method is the polymorphic equivalent of 'fpIsEqualObject'
    except it works on all types.

  * Removed the redundant 'SDivisible' constraint on rotate-left and rotate-right operations.

  * Added unnamed equivalents of 'sBool', 'sWord8' etc; with a following underscore, i.e.,
    'sBool_', 'sWord8_'. The new functions are supported for all base types, chars,
    strings, lists, and tuples.

  * SBV now supports implicit constraints in the query mode, which were previously only
    available before user queries started.

  * Fixed a bug where hash-consing might reuse an expression even though the request might
    have been made at a different type. This is a rare case in SBV to happen due to types,
    but it was possible to exploit it in the Dynamic interface. Thanks to Brian Huffman
    for reporting and diagnosing the issue.

  * Fixed a bug where SBV was reporting incorrect "elapsed" time values, which are
    printed when the 'timing' configuration parameter is specified.

  * Documentation: Jan Path kindly fixed module headers of all the files to produce
    much better looking Haddock documents. Thanks Jan!

  * Added barrel-rotations (sBarrelRotateLeft-Right, svBarrelRotateLeft-Right) which
    can produce better code for verification by bit-blasting the rotation amount.
    It accepts bit-vectors as arguments and an unsigned rotation quantity to keep
    things simple.

  * Added new configuration option 'allowQuantifiedQueries', default is set to False.
    SBV normally doesn't allow quantifiers in a query context, because there are
    issues surrounding 'getValue'. However, Joel Burget pointed out this check
    is too strict for certain scenarios. So, as an escape hatch, you can define
    'allowQuantifiedQueries' to be 'True' and SBV will bypass this check. Of course,
    if you do this, then you are on your own regarding calls to `getValue` with
    quantified parameters! See http://github.com/LeventErkok/sbv/issues/459
    for details.

  * [BACKWARDS COMPATIBILITY] Renamed the class `IEEEFloatConvertable` to
    `IEEEFloatConvertible`. (Typo in name!) Matt Peddie pointed out issues
    regarding conversion of out-of-bounds float and double values to integral
    types. Unfortunately SMTLib does not support these conversions, and we
    had issues in getting Haskell, SMTLib, and C to agree. Summary: These conversions
    are only guaranteed to work if they are done on numbers that lie within the
    representable range of the target type. Thanks to Matt Peddie for pointing out
    the out-of-bounds problem, his help in figuring out the issues.

  * [BACKWARDS COMPATIBILITY] The 'AllSat' result now tracks if search has stopped
    because the solver returned 'Unknown'. Previously this information was not
    displayed.

  * [BACKWARDS COMPATIBILITY, Internal] Several constraints on internal
    classes (such as SymVal, EqSymbolic, OrdSymbolic) were reworked to
    reflect the dependencies better. Strictly speaking this is a backwards
    compatibility breaking change, but I doubt it'll impact any user
    code; though you might have to add some extra constraints if you were
    writing sufficiently polymorphic SBV code. Yell if you find otherwise!

  * [BACKWARDS COMPATIBILITY] SBV now allows user-given names to be duplicated.
    It will implicitly add a suffix to them to distinguish without complaining. (In
    previous versions, we would error out.) The reason for this change is that
    sometimes it's nice to be able to simply give a prefix for a class of names
    and not worry about the actual name itself. (Note that this will cause issues
    if you use model-extraction-via-maps method if we ever make a name unique
    and store it under a different name, but that's hardly ever used feature and
    arguably the right thing to do anyway.) Thanks to Joel Burget for suggesting
    the idea.

  * [BACKWARDS COMPATIBILITY, Internal] SBV is now more strict in how user-queries
    are used, performing certain extra-checks that were not done before. (For instance,
    previously it was possible to mix prove-sat with a query call, which should
    not have been allowed.) If you have any code that breaks for this reason, you
    probably should've written it in some other way to start with. Please get
    in touch if that is the case.

  * [BACKWARDS COMPATIBILITY] You need at least GHC 8.4.1 to compile SBV.
    If you're stuck with an older version, let me know and we'll see if
    we can create a custom version for you; though I'd much rather avoid this
    if at all possible.

  * SBV now supports optimization of goals of SDouble and SFloat types. This is
    done using the lexicographic ordering on floats, and adds on the additional
    constraint that the resulting float is not a NaN. If you use this feature,
    then your float value will be minimized as the corresponding 32 (or 64 for
    doubles) bit word. Note that this methods supports infinities properly, and
    does not distinguish between -0 and +0.

  * Optimization routines have been generalized to work over arbitrary metric-spaces,
    with user-definable mappings. The simplest instance we have added is optimization
    over booleans, by the obvious numeric mapping. Tuples are also supported with
    the usual lexicographic ordering. In addition, SBV can now optimize over
    user-defined enumerations. See "Documentation.SBV.Examples.Optimization.Enumerate" for
    an example.

  * Improved the internal representation of constraints to address performance
    issues See http://github.com/LeventErkok/sbv/issues/460 for details. Thanks to
    Thanks Jeffrey Young for reporting.

### Version 8.0, 2019-01-14

  * This is a major release of SBV, with several BACKWARDS COMPATIBILITY breaking
    changes. Lots of reworking of the internals to modernize the SBV code base.
    A few external API changes happened as well, mainly in terms of renamed
    types/operators to reflect the current state of things. I expect most end user
    programs to carry over unchanged, perhaps needing a bunch of renames. See below
    for details.

  * Transformer stack and `SymbolicT`: This major internal revamping was contributed
    by Brian Schroeder. Brian reworked the internals of SBV to allow for custom monad
    stacks. In particular, there is now a `SymbolicT` monad transformer, which
    generalizes the `Symbolic` monad over an arbitrary base type, allowing users to
    build SBV based symbolic execution engines on top of their own monad infrastructure.

    Brian took the pains to ensure existing users (or those who do not have their
    own monad stack), the transformer capabilities remain transparent. That is,
    your existing code should recompile as is, or perhaps with minor aesthetic
    changes. Please report if you find otherwise, or need help.

    See `Documentation.SBV.Examples.Transformers.SymbolicEval` for an example of
    how to use the transformer based code.

    Thanks to Brian Schroeder for this massive effort to modernize the SBV code-base!

  * Support for tuples: Thanks to Joel Burget, SBV now supports tuple types (up-to
    8-tuples), and allows mixing and matching of lists and tuples arbitrarily
    as symbolic values. For instance `SBV [(Integer, String)]` is a valid type as
    is `SBV [(Integer, [(Char, (Float, String))])]`, with each component symbolically
    represented. Along with `STuple` for regular 2-tuples, there are new types
    for `STupleN` for `N` between 2 to 8, along with `untuple` destructor, and field
    accessors similar to lens: For instance `p^._4` would project the 4th element of
    a tuple that has at least 4 fields. The mixing and matching of field types and
    nesting allows for very rich symbolic value representations. See
    `Documentation.SBV.Examples.Misc.Tuple` for an example.

  * [BACKWARDS COMPATIBILITY] The `Boolean` class is removed, which used to abstract
    over logical connectives. Previously, this class handled 'SBool' and 'Bool', but
    the generality was hardly ever used and caused typing ambiguities. The new
    implementation simplifies boolean operators to simply operate on the `SBool`
    type. Also changed the operator names to fit with all the others by starting
    them with dots. A simple conversion guide:

        * Literal True : true    became   sTrue
        * Literal False: false   became   sFalse
        * Negation     : bNot    became   sNot
        * Conjunction  : &&&     became   .&&
        * Disjunction  : |||     became   .||
        * XOr          : <+>     became   .<+>
        * Nand         : ~&      became   .~&
        * Nor          : ~|      became   .~|
        * Implication  : ==>     became   .=>
        * Iff          : <=>     became   .<=>
        * Aggregate and: bAnd    became   sAnd
        * Aggregate or : bOr     became   sOr
        * Existential  : bAny    became   sAny
        * Universal    : bAll    became   sAll

  * [BACKWARDS COMPATIBILITY, INTERNAL] Historically, SBV focused on bit-vectors and machine
    words, which meant lots of internal types were named suggestive of this heritage.
    With the addition of `SInteger`, `SReal`, `SFloat`, `SDouble` we have expanded
    this, but still remained focused on atomic types. But, thanks largely to
    Joel Burget, SBV now supports symbolic characters, strings, lists, and now
    tuples, and nested tuples/lists, which makes this word-oriented naming confusing.
    To reflect, we made the following internal renamings:

        * SymWord     became      SymVal
        * SW          became      SV
        * CW          became      CV
        * CWVal       became      CVal

    Along with these, many of the internal constructor/variable names also changed in
    a similar fashion.

    For most casual users, these changes should not require any changes. But if you were
    developing libraries on top of SBV, then you will have to adapt to the new schema.
    Please report if there are any gotchas we have forgotten about.

  * [BACKWARDS COMPATIBILITY] When user queries are present, SBV now picks the logic
    "ALL" (as opposed to a suitable variant of bit-vectors as in the past versions).
    This can be overridden by the 'setLogic' command as usual of course. While the new
    choice breaks backwards compatibility, I expect the impact will be minimal, and
    the new behavior matches better with user expectations on how external queries are
    usually employed.

  * [BACKWARDS COMPATIBILITY] Renamed the module `Data.SBV.List.Bounded` to
    `Data.SBV.Tools.BoundedList`.

  * Introduced a `Queriable` class, which simplifies symbolic programming with composite
    user types. See `Documentation.SBV.Examples.ProofTools` directory for several
    use cases and examples.

  * Added function `observeIf`, companion to `observe`. Allows observing of values
    if they satisfy a given predicate.

  * Added function `ensureSat`, which makes sure the solver context is satisfiable
    when called in the query mode. If not, an error will be thrown. Simplifies
    programming when we expect a satisfiable result and want to bail out if otherwise.

  * Added `nil` to `Data.SBV.List`. Added `nil` and `uncons` to `Data.SBV.String`.
    These were inadvertently left out previously.

  * Add `Data.SBV.Tools.BMC` module, which provides a BMC (bounded-model
    checking engine) for traditional state transition systems. See
    `Documentation.SBV.Examples.ProofTools.BMC` for example uses.

  * Add `Data.SBV.Tools.Induction` module, which provides an induction engine
    for traditional state transition systems. Also added several example use
    cases in the directory `Documentation.SBV.Examples.ProofTools`.

### Version 7.13, 2018-12-16

  * Generalize the types of `bminimum` and `bmaximum` by removing the `Num`
    constraint.

  * Change the type of `observe` from: `SymWord a => String -> SBV a -> Symbolic ()`
    to `SymWord a => String -> SBV a -> SBV a`. This allows for more concise observables,
    like this:

        prove $ \x -> observe "lhs" (x+x) .== observe "rhs" (2*x+1)
        Falsifiable. Counter-example:
          s0  = 0 :: Integer
          lhs = 0 :: Integer
          rhs = 1 :: Integer

  * Add `Data.SBV.Tools.Range` module which defines `ranges` and `rangesWith` functions: They
    compute the satisfying contiguous ranges for predicates with a single variable. See
    `Data.SBV.Tools.Range` for examples.

  * Add `Data.SBV.Tools.BoundedFix` module, which defines the operator `bfix` that can be used
    as a bounded fixed-point operator for use in bounded-model-checking like algorithms. See
    `Data.SBV.Tools.BoundedFix` for some example use cases.

  * Fix list-element extraction code, which asserted too strong a constraint. See issue #421
    for details. Thanks to Joel Burget for reporting.

  * New bounded list functions: `breverse`, `bsort`, `bfoldrM`, `bfoldlM`, and `bmapM`.
    Contributed by Joel Burget.

  * Add two new puzzle examples:
       * `Documentation.SBV.Examples.Puzzles.LadyAndTigers`
       * `Documentation.SBV.Examples.Puzzles.Garden`

### Version 7.12, 2018-09-23

  * Modifications to make SBV compile with GHC 8.6.1. (SBV should
    now compile fine with all versions of GHC since 8.0.1; and
    possibly earlier. Please report if you are using a version
    in this range and have issues.)

  * Improve the BoundedMutex example to show a non-fair trace.
    See `Documentation/SBV/Examples/Lists/BoundedMutex.hs`.

  * Improve Haddock documentation links throughout.

### Version 7.11, 2018-09-20

  * Add support for symbolic lists. (That is, arbitrary but fixed length symbolic
    lists of integers, floats, reals, etc. Nested lists are allowed as well.)
    This is building on top of Joel Burget's initial work for supporting symbolic
    strings and sequences, as supported by Z3. Note that the list theory solvers
    are incomplete, so some queries might receive an unknown answer. See
    `Documentation/SBV/Examples/Lists/Fibonacci.hs` for an example, and the
    module `Data.SBV.List` for details.

  * A new module `Data.SBV.List.Bounded` provides extra functions to manipulate
    lists with given concrete bounds. Note that SMT solvers cannot deal with
    recursive functions/inductive proofs in general, so the utilities in this
    file can come in handy when expressing bounded-model-checking style
    algorithms. See `Documentation/SBV/Examples/Lists/BoundedMutex.hs` for a
    simple mutex algorithm proof.

  * Remove dependency on data-binary-ieee754 package; which is no longer
    supported.

### Version 7.10, 2018-07-20
  * [BACKWARDS COMPATIBILITY] '==' and '/=' now always throw an error instead of
    only throwing an error for non-concrete values.
    http://github.com/LeventErkok/sbv/issues/301

  * [BACKWARDS COMPATIBILITY] Array declarations are reworked to take
    an initial value. The call 'newArray' now accepts an optional default
    value, which itself can be symbolic. If provided, the array will return
    the given value for all reads from uninitialized locations. If not given,
    then reads from unwritten locations produce uninterpreted constants. The
    behavior of 'SFunArray' and 'SArray' is exactly the same in this regard.
    Note that this is a backwards-compatibility breaking change, as you need
    to pass a 'Nothing' argument to 'newArray' to get the old behavior.
    (Solver note: If you use 'SFunArray', then defaults are fully supported
    by SBV since these are internally handled, concrete or symbolic. If you
    use 'SArray', which gets translated to SMTLib, then MathSAT and Z3 supports
    default values with both concrete and symbolic cases, CVC4 only supports
    if they are constants. Boolector and Yices don't support default values
    at this point in time, and ABC doesn't support arrays at all.)

  * [BACKWARDS COMPATIBILITY] SMTException type has been renamed to
    SBVException. SBV now throws this exception in more cases to aid in
    building tools on top of SBV that might want to deal with exceptions
    in different ways. (Previously, we used to call 'error' instead.)

  * [BACKWARDS COMPATIBILITY] Rename 'assertSoft' to 'assertWithPenalty', which
    better reflects the nature of this function. Also add extra checks to warn
    the user if optimization constraints are present in a regular sat/prove call.

  * Implement `softConstrain`: Similar to 'constrain', except the solver is
    free to leave it unsatisfied (i.e., leave it false) if necessary to
    find a satisfying solution. Useful in modeling conditions that are
    "nice-to-have" but not "required." Note that this is similar to
    'assertWithPenalty', except it works in non-optimization contexts.
    See `Documentation.SBV.Examples.Misc.SoftConstrain` for a simple example.

  * Add 'CheckedArithmetic' class, which provides bit-vector arithmetic
    operations that do automatic underflow/overflow checking. The operations
    follow their regular counter-parts, with an exclamation mark added at
    the end: +!, -!, *!, /!. There is also negateChecked, for the same
    function on unary negation. If you program using these functions,
    then you can call 'safe' on the resulting programs to make sure
    these operations never cause underflow and overflow conditions.

  * Similar to above, add 'sFromIntegralChecked', providing overflow/underflow
    checks for cast operations.

  * Add `Documentation.SBV.Examples.BitPrecise.BrokenSearch` module to show the
    use of overflow checking utilities, using the classic broken binary search
    example from http://ai.googleblog.com/2006/06/extra-extra-read-all-about-it-nearly.html

  * Fix an issue where SBV was not sending array declarations to the SMT-solver
    if there were no explicit constraints. Thanks to Oliver Charles for reporting.

  * Rework 'SFunArray' implementation, addressing performance issues. We now
    carefully memoize elements as we do the look-ups. This addresses several
    performance issues that came up; hopefully providing some relief. The
    function 'mkSFunArray' is also removed, which used to lift Haskell
    functions to such arrays, often used to implement initial values. Now,
    if a read is done on an unwritten element of 'SFunArray' we get an
    uninterpreted constant. This is inline with how 'SArray' works, and
    is consistent. The old 'SFunArray' implementation based on functions
    is no longer available, though it is easy to implement it in user-space
    if needed. Please get in contact if this proves to be an issue.

  * Add 'freshArray' to allow for creation of existential fresh arrays in the query mode.
    This is similar to 'newArray' which works in the Symbolic mode, and is analogous to
    'freshVar'. Most users shouldn't need this as 'newArray' calls should suffice. Only
    use if you need a brand new array after switching to query mode.

  * SBV now rejects queries if universally quantified inputs are present. Previously
    these were allowed to go through, but in general skolemization makes the corresponding
    variables unusable in the query context. See http://github.com/LeventErkok/sbv/issues/407
    for details. If you have an actual use case for such a feature, please get in
    touch. Thanks to Brian Schroeder for reporting this anomaly.

  * Export 'addSValOptGoal' from 'Data.SBV.Internals', to help with 'Metric' class
    instantiations. Requested by Dan Rosen.

  * Export 'registerKind' from 'Data.SBV.Internals', to help with custom array declarations.
    Thanks to Brian Schroeder for the patch.

  * If an asynchronous exception is caught, SBV now throws it back without further processing.
    (For instance, if the backend solver gets killed. Previously we were turning these into
    synchronous errors.) Thanks to Oliver Charles for pointing out this corner case.

### Version 7.9, 2018-06-15

  * Add support for bit-vector arithmetic underflow/overflow detection. The new
    'ArithmeticOverflow' class captures conditions under which addition, subtraction,
    multiplication, division, and negation can underflow/overflow for
    both signed and unsigned bit-vector values. The implementation is based on
    http://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/z3prefix.pdf,
    and can be used to detect overflow caused bugs in machine arithmetic.
    See `Data.SBV.Tools.Overflow` for details.

  * Add 'sFromIntegralO', which is the overflow/underflow detecting variant
    of 'sFromIntegral'. This function returns (along with the converted
    result), a pair of booleans showing whether the conversion underflowed
    or overflowed.

  * Change the function 'getUnknownReason' to return a proper data-type
    ('SMTReasonUnknown') as opposed to a mere string. This is at the
    query level. Similarly, change `Unknown` result to return the same
    data-type at the sat/prove level.

  * Interpolants: With Z3 4.8.0 release, Z3 folks have dropped support
    for producing interpolants. If you need interpolants, you will have
    to use the MathSAT backend now. Also, the MathSAT API is slightly
    different from how Z3 supported interpolants as well, which means
    your old code will need some modifications. See the example in
    Documentation.SBV.Examples.Queries.Interpolants for the new usage.

  * Add 'constrainWithAttribute' call, which can be used to attach
    arbitrary attribute to a constraint. Main use case is in interpolant
    generation with MathSAT.

  * C code generation: SBV now spits out linker flag -lm if needed.
    Thanks to Matt Peddie for reporting.

  * Code reorg: Simplify constant mapping table, by properly accounting
    for negative-zero floats.

  * Export 'sexprToVal' for the class SMTValue, which allows for custom
    definitions of value extractions. Thanks to Brian Schroeder for the
    patch.

  * Export 'Logic' directly from Data.SBV. (Previously was from Control.)

  * Fix a long standing issue (ever since we introduced queries) where
    'sAssert' calls were run in the context of the final output boolean,
    which is simply the wrong thing to do.

### Version 7.8, 2018-05-18

  * Fix printing of min-bounds for signed 32/64 bit numbers in C
    code generation: These are tricky since C does not allow
    -min_value as a valid literal!  Instead we use the macros provided in
    stdint.h. Thanks to Matt Peddie for reporting this corner case.

  * Fix translation of the `abs` function in C code generation, making
    sure we use the correct variant. Thanks to Matt Peddie for reporting.

  * Fix handling of tables and arrays in pushed-contexts. Previously,
    we used initializers to get table/array values stored properly.
    However, this trick does not work if we are in a pushed-context;
    since a pop can forget the corresponding assignments. SBV now
    handles this corner case properly, by using tracker assertions
    to keep track of what array values must be restored at each pop.
    Thanks to Martin Brain on the SMTLib mailing list for the
    suggestion. (See http://github.com/LeventErkok/sbv/issues/374
    for details.)

  * Fix corner case in ite branch equality with float/double arguments,
    where we were previously confusing +/-0 as equal to each other.
    Thanks to Matt Peddie for reporting.

  * Add a call 'cgOverwriteFiles', which suppresses code-generation
    prompts for overwriting files and quiets the prompts during
    code generation. Thanks to Matt Peddie for the suggestion.

  * Add support for uninterpreted function introductions in the query
    mode. Previously, this was only allowed before the query started,
    now we fully support uninterpreted functions in all modes.

  * New example: Documentation/SBV/Examples/Puzzles/HexPuzzle.hs,
    showing how to code cover properties using SBV, using a form
    of bounded model checking.

### Version 7.7, 2018-04-29

  * Add support for Symbolic characters ('SChar') and strings ('SString'.)
    Thanks to Joel Burget for the initial implementation.

    The 'SChar' type currently corresponds to the Latin-1 character
    set, and is thus a subset of the Haskell 'Char' type. This is
    due to the current limitations in SMT-solvers. However, there
    is a pending SMTLib proposal to support unicode, and SBV will track
    these changes to have full unicode support: For further details
    see: https://smt-lib.org/theories-UnicodeStrings.shtml

    The 'SString' type is the type of symbolic strings, consisting
    of characters from the Latin-1 character set currently, just
    like the planned 'SChar' improvements. Note that an 'SString'
    is *not* simply a list of 'SChar' values: It is a symbolic
    type of its own and is processed as a single item. Conversions
    from list of characters is possible (via the 'implode' function).
    In the other direction, one cannot generally 'explode' a string,
    since it may be of arbitrary length and thus we would not know
    what concrete list to map it to. This is a bit unlike Haskell,
    but the differences dissipate quickly in general, and the power
    of being able to deal with a string as a symbolic entity on its
    own opens up many verification possibilities.

    Note that currently only Z3 and CVC4 has support for this logic,
    and they do differ in some details. Various character/string
    operations are supported, including length, concatenation,
    regular-expression matching, substring operations, recognizers, etc.
    If you use this logic, you are likely to find bugs in solvers themselves
    as support is rather new: Please report.

  * If unsat-core extraction is enabled, SBV now returns the unsat-core
    directly with in a solver result. Thanks to Ara Adkins for the
    suggestion.

  * Add 'observe'. This function allows internal expressions to be
    given values, which will be part of the satisfying model or
    the counter-example upon model construction. Useful for tracking
    expected/returned values. Also works with quickCheck.

  * Revamp Haddock documentation, hopefully easier to follow now.

  * Slightly modify the generated-C headers by removing whitespace.
    This allows for certain "lint" rules to pass when SBV generated
    code is used in conjunction with a larger code base. Thanks
    to Greg Horn for the pull request.

  * Improve implementation of 'svExp' to match that of '.^', making
    it more defined when the exponent is constant. Thanks to Brian
    Huffman for the patch.

  * Export the underlying polynomial representation for algorithmic
    reals from the Internals module for further user processing.
    Thanks  to Jan Path for the patch.

### Version 7.6, 2018-03-18

  * GHC 8.4.1 compatibility: Work around compilation issues. SBV
    now compiles cleanly with GHC 8.4.1.

  * Define and export sWordN, sWordN_, sIntN_, from the Dynamic
    interface, which simplifies creation of variables of arbitrary
    bit sizes. These are similar to sWord8, sInt8, etc.; except
    they create dynamic counterparts that can be of arbitrary bit size.

### Version 7.5, 2018-01-13

  * Remove obsolete references to tactics in a few haddock comments. Thanks
    to Matthew Pickering for reporting.

  * Added logic Logic_NONE, to be used in cases where SBV should not
    try to set the logic. This is useful when there is no viable value to
    set, and the back-end solver doesn't understand the SMT-Lib convention
    of using "ALL" as the logic name. (One example of this is the Yices
    solver.)

  * SBV now returns SMTException (instead of just calling error) in case
    the backend solver responds with error message. The type SMTException
    can be caught by the user programs, and it includes many fields as an
    indication of what went wrong. (The command sent, what was expected,
    what was seen, etc.) Note that if this exception is ever caught, the
    backend solver is no longer alive: You should either just throw it,
    or perform proper clean-up on your user code as required to set up
    a new context. The provided show instance formats the exception nicely
    for display purposes. See http://github.com/LeventErkok/sbv/issues/335
    for details and thanks to Brian Huffman for reporting.

  * SIntegral class now has Integral as a super-class, which ensures the
    base-type it's used at is Integral. This was already true for all instances,
    so we are just making it more explicit.

  * Improve the implementation of .^ (exponentiation) to cover more cases,
    in particular signed exponents are now OK so long as they are concrete
    and positive, following Haskell convention.

  * Removed the 'FromBits' class. Its functionality is now merged with the
    new 'SFiniteBits' class, see below.

  * Introduce 'SFiniteBits' class, which only incorporates finite-words in it,
    i.e., SWord/SInt for 8-16-32-64. In particular it leaves out SInteger,
    SFloat, SDouble, and SReal. Important in recognizing bit-vectors of
    finite size, essentially. Here are the methods:

        class (SymWord a, Num a, Bits a) => SFiniteBits a where
            sFiniteBitSize      :: SBV a -> Int                     -- ^ Bit size
            lsb                 :: SBV a -> SBool                   -- ^ Least significant bit of a word, always stored at index 0.
            msb                 :: SBV a -> SBool                   -- ^ Most significant bit of a word, always stored at the last position.
            blastBE             :: SBV a -> [SBool]                 -- ^ Big-endian blasting of a word into its bits. Also see the 'FromBits' class.
            blastLE             :: SBV a -> [SBool]                 -- ^ Little-endian blasting of a word into its bits. Also see the 'FromBits' class.
            fromBitsBE          :: [SBool] -> SBV a                 -- ^ Reconstruct from given bits, given in little-endian
            fromBitsLE          :: [SBool] -> SBV a                 -- ^ Reconstruct from given bits, given in little-endian
            sTestBit            :: SBV a -> Int -> SBool            -- ^ Replacement for 'testBit', returning 'SBool' instead of 'Bool'
            sExtractBits        :: SBV a -> [Int] -> [SBool]        -- ^ Variant of 'sTestBit', where we want to extract multiple bit positions.
            sPopCount           :: SBV a -> SWord8                  -- ^ Variant of 'popCount', returning a symbolic value.
            setBitTo            :: SBV a -> Int -> SBool -> SBV a   -- ^ A combo of 'setBit' and 'clearBit', when the bit to be set is symbolic.
            fullAdder           :: SBV a -> SBV a -> (SBool, SBV a) -- ^ Full adder, returns carry-out from the addition. Only for unsigned quantities.
            fullMultiplier      :: SBV a -> SBV a -> (SBV a, SBV a) -- ^ Full multiplier, returns both high and low-order bits. Only for unsigned quantities.
            sCountLeadingZeros  :: SBV a -> SWord8                  -- ^ Count leading zeros in a word, big-endian interpretation
            sCountTrailingZeros :: SBV a -> SWord8                  -- ^ Count trailing zeros in a word, big-endian interpretation

    Note that the functions 'sFiniteBitSize', 'sCountLeadingZeros', and 'sCountTrailingZeros' are
    new. Others have existed in SBV before, we are just grouping them together now in this new class.

  * Tightened certain signatures where SBV was too liberal, using the SFiniteBits class. New signatures are:

         sSignedShiftArithRight :: (SFiniteBits a, SIntegral b) => SBV a -> SBV b -> SBV a
         crc                    :: (SFiniteBits a, SFiniteBits b) => Int -> SBV a -> SBV b -> SBV b
         readSTree              :: (SFiniteBits i, SymWord e) => STree i e -> SBV i -> SBV e
         writeSTree             :: (SFiniteBits i, SymWord e) => STree i e -> SBV i -> SBV e -> STree i e

    Thanks to Thomas DuBuisson for reporting.

### Version 7.4, 2017-11-03

  * Export queryDebug from the Control module, allowing custom queries to print
    debugging messages with the verbose flag is set.

  * Relax value-parsing to allow for non-standard output from solvers. For
    instance, MathSAT/Yices prints reals as integers when they do not have a
    fraction. We now support such cases, relaxing the standard slightly. Thanks
    to Geoffrey Ramseyer for reporting.

  * Fix optimization routines when applied to signed-bitvector goals. Thanks
    to Anders Kaseorg for reporting. Since SMT-Lib does not distinguish between
    signed and unsigned bit-vectors, we have to be careful when expressing goals
    that are over signed values. See http://github.com/LeventErkok/sbv/issues/333
    for details.

### Version 7.3, 2017-09-06

  * Query mode: Add support for arrays in query mode. Thanks to Brad Hardy for
    providing the use-case and debugging help.

  * Query mode: Add support for tables. (As used by 'select' calls.)

### Version 7.2, 2017-08-29

  * Reworked implementation of shifts and rotates: When a signed quantity was
    being shifted right by more than its size, SBV used to return 0. Robert Dockins pointed
    out that the correct answer is actually -1 in such cases. The new implementation
    merges the dynamic and typed interfaces, and drops support for non-constant shifts
    of unbounded integers, which is not supported by SMTLib. Thanks to Robert for
    reporting the issue and identifying the root cause.

  * Rework how quantifiers are handled: We now generate separate asserts for
    prefix-existentials. This allows for better (smaller) quantified code, while
    preserving semantics.

  * Rework the interaction between quantifiers and optimization routines.
    Optimization routines now properly handle quantified formulas, so long as the
    quantified metric does not involve any universal quantification itself. Thanks
    to Matthew Danish for reporting the issue.

  * Development/Infrastructure: Lots of work around the continuous integration
    for SBV. We now build/test on Linux/Mac/Windows on every commit. Thanks to
    Travis/Appveyor for providing free remote infrastructure. There are still
    gotchas and some reductions in tests due to host capacity issues. If you
    would like to be involved and improve the test suite, please get in touch!

### Version 7.1, 2017-07-29

  * Add support for 'getInterpolant' in Query mode.

  * Support for SMT-results that can contain multi-line strings, which
    is rare but it does happen. Previously SBV incorrectly interpreted such
    responses to be erroneous.

  * Many improvements to build infrastructure and code clean-up.

  * Fix a bug in the implementation of `svSetBit`. Thanks to Robert Dockins
    for the report.

### Version 7.0, 2017-07-19

  * NB. SBV now requires GHC >= 8.0.1 to compile. If you are stuck with an older
    version of GHC, please get in contact.

  * This is a major rewrite of the internals of SBV, and is a backwards compatibility
    breaking release. While we kept the top-level and most commonly used APIs the
    same (both types and semantics), much of the internals and advanced features
    have been rewritten to move SBV to a new model of execution: SBV no longer
    runs your program symbolically and calls the SMT solver afterwards. Instead,
    the interaction with the solver happens interleaved with the actual program execution.
    The motivation is to allow the end-users to send/receive arbitrary SMTLib
    commands to the solver, instead of the cooked-up recipes. SBV still provides
    all the recipes for its existing functionality, but users can now interact
    with the solver directly. See the module `Data.SBV.Control` for the main
    API, together with the new functions 'runSMT' and 'runSMTWith'.

  * The 'Tactic' based solver control (introduced in v6.0) is completely removed, and
    is replaced by the above described mechanism which gives the user a lot of
    flexibility instead. Use queries for anything that required a tactic before.

  * The call 'allSat' has been reworked so it performs only one call to the underlying
    solver and repeatedly issues check-sat to get new assignments. This differs from the
    previous implementation where we spun off a new call to the executable for each
    successive model. While this is more efficient and much more preferable, it also
    means that the results are no longer lazily computed: If there is an infinite number
    of solutions (or a very large number), you can no longer merely do a 'take' on the result.
    While this is inconvenient, it fits better with our new methodology of query based
    interaction. Note that the old behavior can be modeled, if required, by the user; by explicitly
    interleaving the calls to 'sat.' Furthermore, we now provide a new configuration
    parameter named 'allSatMaxModelCount' which can be used to limit the number models we
    seek. The default is to get all models, however long that might take.

  * The Bridge modules (`Data.SBV.Bridge.Yices`, `Data.SBV.Bridge.Z3`) etc. are
    all removed. The bridge functionality was hardly used, where different solvers
    were much easier to access using the `with` functions. (Such as `proveWith`,
    `satWith` etc.) This should result in no loss of functionality, except for
    occasional explicit mention of solvers in your code, if you were using
    bridge modules to start with.

  * Optimization routines have been changed to take a priority as an argument, (i.e.,
    Lexicographic, Independent, etc.). The old method of supplying the priority
    via tactics is no longer supported.

  * Pareto-front extraction has been reworked, reflecting the changes in Z3 for
    this functionality. Since pareto-fronts can be infinite in number, the user
    is now allowed to specify a "limit" to stop the solver from querying ad
    infinitum. If the limit is not specified, then sbv will query till it
    exhausts all the pareto-fronts, or till it runs out of memory in case there
    is an infinite number of them.

  * Extraction of unsat-cores has changed. To use this feature, we now use
    custom queries. See `Data.SBV.Examples.Misc.UnsatCore` for an example.
    Old style of unsat-core extraction is no longer supported.

  * The 'timing' option of SMTConfig has been reworked. Since we now start the
    solver immediately, it is no longer sensible to distinguish between "SBV" time,
    "translation" time etc. Instead, we print one simple "Elapsed" time if requested.
    If you need a detailed timing analysis, use the new 'transcript' option to
    SMTConfig: It will produce a file with precise timing intervals for each
    command issued to help you figure out how long each step took.

  * The following functions have been reworked, so they now also return
    the time-elapsed for each solver:

        satWithAll   :: Provable a => [SMTConfig] -> a -> IO [(Solver, NominalDiffTime, SatResult)]
        satWithAny   :: Provable a => [SMTConfig] -> a -> IO  (Solver, NominalDiffTime, SatResult)
        proveWithAll :: Provable a => [SMTConfig] -> a -> IO [(Solver, NominalDiffTime, ThmResult)]
        proveWithAny :: Provable a => [SMTConfig] -> a -> IO  (Solver, NominalDiffTime, ThmResult)

  * Changed the way `satWithAny` and `proveWithAny` works. Previously, these
    two functions ran multiple solvers, and took the result of the first
    one to finish, killing all the others. In addition, they *waited* for
    the still-running solvers to finish cleaning-up, as sending a 'ThreadKilled'
    is usually not instantaneous. Furthermore, a solver might simply take
    its time! We now send the interrupt but do not wait for the process to
    actually terminate. In rare occasions this could create zombie processes
    if you use a solver that is not cooperating, but we have seen not insignificant
    speed-ups for regular usage due to ThreadKilled wait times being rather long.

  * Configuration option `useLogic` is removed. If required, this should
    be done by a call to the new 'setLogic' function:

        setLogic QF_NRA

  * Configuration option `timeOut` is removed. This was rarely used, and the solver
    support was rather sketchy. We now have a better mechanism in the query mode
    for timeouts, where it really matters. Please get in touch if you relied on
    this old mechanism. Correspondingly, the functions `isTheorem`, `isSatisfiable`,
    `isTheoremWith` and `isSatisfiableWith` had their time-out arguments removed
    and return types simplified.

  * The function 'isSatisfiableInCurrentPath' is removed. Proper queries should be used
    for what this function tentatively attempted to provide. Please get in touch
    if you relied on this function and want to restructure your code to use proper queries.

  * Configuration option 'smtFile' is removed. Instead use 'transcript' now, which
    provides a much more detailed output that is directly loadable to a solver
    and has an accurate account of precisely what SBV sent.

  * Enumerations are now much easier to use symbolically, with the addition
    of the template-haskell splice mkSymbolicEnumeration. See `Data/SBV/Examples/Misc/Enumerate.hs`
    for an example.

  * Thanks to Kanishka Azimi, our external test suite is now run by
    Tasty! Kanishka modernized the test suite, and reworked the
    infrastructure that was showing its age. Thanks!

  * The function pConstrain and the Data.SBV.Tools.ExpectedValue are
    removed. Probabilistic constraints were rarely used, and if
    necessary can be implemented outside of SBV. If you were using
    this feature, please get in contact.

  * SArray and SFunArray has been reworked, and they no longer take
    and initial value. Similarly resetArray has been removed, as it
    did not really do what it advertised. If an initial value is needed,
    it is best to code this explicitly in your model.

### Version 6.1, 2017-05-26

  * Add support for unsat-core extraction. To use this feature, use
    the `namedConstraint` function:

        namedConstraint :: String -> SBool -> Symbolic ()

    to associate a label to a constrain or a boolean term that
    can later be labeled by the backend solver as belonging to the
    unsat-core.

    Unsat-cores are not enabled by default since they can be
    expensive; to use:

        satWith z3{getUnsatCore=True} $ do ...

    In the programmatic API, the function:

        extractUnsatCore :: Modelable a => a -> Maybe [String]

    can be used to programmatically extract the unsat-core. Note that
    backend solvers will only include the named expressions in the unsat-core,
    i.e., any unnamed yet part-of-the-core-unsat expressions will be missing;
    as speculated in the SMT-Lib document itself.

    Currently, Z3, MathSAT, and CVC4 backends support unsat-cores.

    (Thanks to Rohit Ramesh for the suggestion leading to this feature.)

  * Added function `distinct`, which returns true if all the elements of the
    given list are different. This function replaces the old `allDifferent`
    function, which is now removed. The difference is that `distinct` will produce
    much better code for SMT-Lib. If you used `allDifferent` before, simply
    replacing it with `distinct` should work.

  * Add support for pseudo-boolean operations:

          pbAtMost           :: [SBool]        -> Int -> SBool
          pbAtLeast          :: [SBool]        -> Int -> SBool
          pbExactly          :: [SBool]        -> Int -> SBool
          pbLe               :: [(Int, SBool)] -> Int -> SBool
          pbGe               :: [(Int, SBool)] -> Int -> SBool
          pbEq               :: [(Int, SBool)] -> Int -> SBool
          pbMutexed          :: [SBool]               -> SBool
          pbStronglyMutexed  :: [SBool]               -> SBool

    These functions, while can be directly coded in SBV, produce better
    translations to SMTLib for more efficient solving of cardinality constraints.
    Currently, only Z3 supports pseudo-booleans directly. For all other solvers,
    SBV will translate these to equivalent terms that do not require special
    functions.

  * The function getModel has been renamed to getAssignment. (The former name is
    now available as a query command.)

  * Export `SolverCapabilities` from `Data.SBV.Internals`, in case users want access.

  * Move code-generation facilities to `Data.SBV.Tools.CodeGen`, no longer exporting
    the relevant functions directly from `Data.SBV`. This could break existing code,
    but the fix should be as simple as `import Data.SBV.Tools.CodeGen`.

  * Move the following two functions to `Data.SBV.Internals`:

         compileToSMTLib
         generateSMTBenchmarks

    If you use them, please `import Data.SBV.Internals`.

  * Reorganized `EqSymbolic` and `EqOrd` classes to collect some of the
    similarly named function together. Users should see no impact due to this change.


### Version 6.0, 2017-05-07

  * This is a backwards compatibility breaking release, hence the major version
    bump from 5.15 to 6.0:

       - Most of existing code should work with no changes.
       - Old code relying on some features might require extra imports,
         since we no longer export some functionality directly from `Data.SBV`.
         This was done in order to reduce the number of exported items to
         avoid extra clutter.
       - Old optimization features are removed, as the new and much improved
         capabilities should be used instead.

  * The next two bullets cover new features in SBV regarding optimization, based
    on the capabilities of the z3 SMT solver. With this release SBV gains the
    capability optimize objectives, and solve MaxSAT problems; by appropriately
    employing the corresponding capabilities in z3. A good review of these features
    as implemented by Z3, and thus what is available in SBV is given in this
    paper: http://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/nbjorner-scss2014.pdf

  * SBV now allows for  real or integral valued metrics. Goals can be lexicographically
    (default), independently, or pareto-front optimized. Currently, only the z3 backend
    supports optimization routines.

    Optimization can be done over bit-vector, real, and integer goals. The relevant
    functions are:

        - `minimize`: Minimize a given arithmetic goal
        - `maximize`: Minimize a given arithmetic goal

    For instance, a call of the form

         minimize "name-of-goal" $ x + 2*y

    Minimizes the arithmetic goal x+2*y, where x and y can be bit-vectors, reals,
    or integers. Such goals will be lexicographically optimized, i.e., in the order
    given. If there are multiple goals, then user can also ask for independent
    optimization results, or pareto-fronts.

    Once the objectives are given, a top level call to `optimize` (similar to `prove`
    and `sat`) performs the optimization.

  * SBV now implements soft-asserts. A soft assertion is a hint to the SMT solver that
    we would like a particular condition to hold if *possible*. That is, if there is
    a solution satisfying it, then we would like it to hold. However, if the set of
    constraints is unsatisfiable, then a soft-assertion can be violated by incurring
    a user-given numeric penalty to satisfy the remaining constraints. The solver then
    tries to minimize the penalty, i.e., satisfy as many of the soft-asserts as possible
    such that the total penalty for those that are not satisfied is minimized.

    Note that `assertSoft` works well with optimization goals (minimize/maximize etc.),
    and are most useful when we are optimizing a metric and thus some of the constraints
    can be relaxed with a penalty to obtain a good solution.

  * SBV no longer provides the old optimization routines, based on iterative and quantifier
    based methods. Those methods were rarely used, and are now superseded by the above
    mechanism. If the old code is needed, please contact for help: They can be resurrected
    in your own code if absolutely necessary.

  * (NB. This feature is deprecated in 7.0, see above for its replacement.)
    SBV now implements tactics, which allow the user to navigate the proof process.
    This is an advanced feature that most users will have no need of, but can become
    handy when dealing with complicated problems. Users can, for instance, implement
    case-splitting in a proof to guide the underlying solver through. Here is the list
    of tactics implemented:

        - `CaseSplit`         : Case-split, with implicit coverage. Bool says whether we should be verbose.
        - `CheckCaseVacuity`  : Should the case-splits be checked for vacuity? (Default: True.)
        - `ParallelCase`      : Run case-splits in parallel. (Default: Sequential.)
        - `CheckConstrVacuity`: Should constraints be checked for vacuity? (Default: False.)
        - `StopAfter`         : Time-out given to solver, in seconds.
        - `CheckUsing`        : Invoke with check-sat-using command, instead of check-sat
        - `UseLogic`          : Use this logic, a custom one can be specified too
        - `UseSolver`         : Use this solver (z3, yices, etc.)
        - `OptimizePriority`  : Specify priority for optimization: Lexicographic (default), Independent, or Pareto.

  * Name-space clean-up. The following modules are no longer automatically exported
    from Data.SBV:

        - `Data.SBV.Tools.ExpectedValue` (computing with expected values)
        - `Data.SBV.Tools.GenTest` (test case generation)
        - `Data.SBV.Tools.Polynomial` (polynomial arithmetic, CRCs etc.)
        - `Data.SBV.Tools.STree` (full symbolic binary trees)

    To use the functionality of these modules, users must now explicitly import the corresponding
    module. Not other changes should be needed other than the explicit import.

  * Changed the signatures of:

          isSatisfiableInCurrentPath :: SBool -> Symbolic Bool
        svIsSatisfiableInCurrentPath :: SVal  -> Symbolic Bool

    to:

          isSatisfiableInCurrentPath :: SBool -> Symbolic (Maybe SatResult)
        svIsSatisfiableInCurrentPath :: SVal  -> Symbolic (Maybe SatResult)

    which returns the result in case of SAT. This is more useful than before. This is
    backwards-compatibility breaking, but is more useful. (Requested by Jared Ziegler.)

  * Add instance `Provable (Symbolic ())`, which simply stands for returning true
    for proof/sat purposes. This allows for simpler coding, as constrain/minimize/maximize
    calls (which return unit) can now be directly sat/prove processed, without needing
    a final call to return at the end.

  * Add type synonym `Goal` (for `Symbolic ()`), in order to simplify type signatures

  * SBV now properly adds check-sat commands and other directives in debugging output.

  * New examples:
      - Data.SBV.Examples.Optimization.LinearOpt: Simple linear-optimization example.
      - Data.SBV.Examples.Optimization.Production: Scheduling machines in a shop
      - Data.SBV.Examples.Optimization.VM: Scheduling virtual-machines in a data-center

### Version 5.15, 2017-01-30

  * Bump up dependency on CrackNum >= 1.9, to get access to hexadecimal floats.
  * Improve time/tracking-print code. Thanks to Iavor Diatchki for the patch.

### Version 5.14, 2017-01-12

  * Bump up QuickCheck dependency to >= 2.9.2 to avoid the following quick-check
    bug <http://github.com/nick8325/quickcheck/issues/113>, which transitively impacted
    the quick-check as implemented by SBV.

  * Generalize casts between integral-floats, using the rounding mode round-nearest-ties-to-even.
    Previously calls to sFromIntegral did not support conversion to floats since it needed
    a rounding mode. But it does make sense to support them with the default mode. If a different
    mode is needed, use the function 'toSFloat' as before, which takes an explicit rounding mode.

### Version 5.13, 2016-10-29

  * Fix broken links, thanks to Stephan Renatus for the patch.

  * Code generation: Create directory path if it does not exist. Thanks to Robert Dockins
    for the patch.

  * Generalize the type of sFromIntegral, dropping the Bits requirement. In turn, this
    allowed us to remove sIntegerToSReal, since sFromIntegral can be used instead.

  * Add support for sRealToSInteger. (Essentially the floor function for SReal.)

  * Several space-leaks fixed for better performance. Patch contributed by Robert Dockins.

  * Improved Random instance for Rational. Thanks to Joe Leslie-Hurd for the idea.

### Version 5.12, 2016-06-06

  * Fix GHC8.0 compilation issues, and warning clean-up. Thanks to Adam Foltzer for the bulk
    of the work and Tom Sydney Kerckhove for the initial patch for 8.0 compatibility.

  * Minor fix to printing models with floats when the base is 2/16, making sure the alignment
    is done properly accommodating for the crackNum output.

  * Wait for external process to die on exception, to avoid spawning zombies. Thanks to
    Daniel Wagner for the patch.

  * Fix hash-consed arrays: Previously we were caching based only on elements, which is not
    sufficient as you can have conflicts differing only on the address type, but same contents.
    Thanks to Brian Huffman for reporting and the corresponding patch.

### Version 5.11, 2016-01-15

  * Fix documentation issue; no functional changes

### Version 5.10, 2016-01-14

  * Documentation: Fix a bunch of dead http links. Thanks to Andres Sicard-Ramirez
    for reporting.

  * Additions to the Dynamic API:

       * svSetBit                  : set a given bit
       * svBlastLE, svBlastBE      : Bit-blast to big/little endian
       * svWordFromLE, svWordFromBE: Unblast from big/little endian
       * svAddConstant             : Add a constant to an SVal
       * svIncrement, svDecrement  : Add/subtract 1 from an SVal

### Version 5.9, 2016-01-05

  * Default definition for 'symbolicMerge', which allows types that are
    instances of 'Generic' to have an automatically derivable merge (i.e.,
    ite) instance. Thanks to Christian Conkle for the patch.

  * Add support for "non-model-vars," where we can now tell SBV not
    to take into account certain variables from a model-building
    perspective. This comes handy in doing an `allSat` calls where
    there might be witness variables that we do not care the uniqueness
    for. See `Data/SBV/Examples/Misc/Auxiliary.hs` for an example, and
    the discussion in http://github.com/LeventErkok/sbv/issues/208 for
    motivation.

  * Yices interface: If Reals are used, then pick the logic QF_UFLRA, instead
    of QF_AUFLIA. Unfortunately, logic selection remains tricky since the SMTLib
    story for logic selection is rather messy. Other solvers are not impacted
    by this change.

### Version 5.8, 2016-01-01

  * Fix some typos
  * Add 'svEnumFromThenTo' to the Dynamic interface, allowing dynamic construction
    of [x, y .. z] and [x .. y] when the involved values are concrete.
  * Add 'svExp' to the Dynamic interface, implementing exponentiation

### Version 5.7, 2015-12-21

  * Export `HasKind(..)` from the Dynamic interface. Thanks to Adam Foltzer for the patch.
  * More careful handling of SMT-Lib reserved names.
  * Update tested version of MathSAT to 5.3.9
  * Generalize `sShiftLeft`/`sShiftRight`/`sRotateLeft`/`sRotateRight` to work with signed
    shift/rotate amounts, where negative values revert the direction. Similar
    generalizations are also done for the dynamic variants.

### Version 5.6, 2015-12-06

  * Minor changes to how we print models:
  * Align by the type
  * Always print the type (previously we were skipping for Bool)

  * Rework how SBV properties are quick-checked; much more usable and robust

  * Provide a function `sbvQuickCheck`, which is essentially the same as
    quickCheck, except it also returns a boolean. Useful for the
    programmable API. (The dynamic version is called `svQuickCheck`.)

  * Several changes/additions in support of the sbvPlugin development:
  * Data.SBV.Dynamic: Define/export `svFloat`/`svDouble`/`sReal`/`sNumerator`/`sDenominator`
  * Data.SBV.Internals: Export constructors of `Result`, `SMTModel`,
    and the function `showModel`
  * Simplify how Uninterpreted-types are internally represented.

### Version 5.5, 2015-11-10

  * This is essentially the same release as 5.4 below, except to allow SBV compile
    with GHC 7.8 series. Thanks to Adam Foltzer for the patch.

### Version 5.4, 2015-11-09

  * Add 'sAssert', which allows users to pepper their code with boolean conditions, much like
    the usual ASSERT calls. Note that the semantics of an 'sAssert' is that it is a NOOP, i.e.,
    it simply returns its final argument. Use in coordination with 'safe' and 'safeWith', see below.

  * Implement 'safe' and 'safeWith', which statically determine all calls to 'sAssert'
    being safe to execute. Any violations will be flagged.

  * SBV->C: Translate 'sAssert' calls to dynamic checks in the generated C code. If this is
    not desired, use the 'cgIgnoreSAssert' function to turn it off.

  * Add 'isSafe': Which converts a 'SafeResult' to a 'Bool', when we are only interested
    in a boolean result.

  * Add Data/SBV/Examples/Misc/NoDiv0 to demonstrate the use of the 'safe' function.

### Version 5.3, 2015-10-20

  * Main point of this release to make SBV compile with GHC 7.8 again, to accommodate mainly
    for Cryptol. As Cryptol moves to GHC >= 7.10, we intend to remove the "compatibility" changes
    again. Thanks to Adam Foltzer for the patch.

  * Minor mods to how bitvector equality/inequality are translated to SMTLib. No user visible
    impact.

### Version 5.2, 2015-10-12

  * Regression on 5.1: Fix a minor bug in base 2/16 printing where uninterpreted constants were
    not handled correctly.

### Version 5.1, 2015-10-10

  * fpMin, fpMax: If these functions receive +0/-0 as their two arguments, i.e., both
    zeros but alternating signs in any order, then SMTLib requires the output to be
    nondeterministically chosen. Previously, we fixed this result as +0 following the
    interpretation in Z3, but Z3 recently changed and now incorporates the nondeterministic
    output. SBV similarly changed to allow for non-determinism here.

  * Change the types of the following Floating-point operations:

        * sFloatAsSWord32, sFloatAsSWord32, blastSFloat, blastSDouble

    These were previously coded as relations, since NaN values were not representable
    in the target domain uniquely. While it was OK, it was hard to use them. We now
    simply implement these as functions, and they are underspecified if the inputs
    are NaNs: In those cases, we simply get a symbolic output. The new types are:

       * sFloatAsSWord32  :: SFloat  -> SWord32
       * sDoubleAsSWord64 :: SDouble -> SWord64
       * blastSFloat      :: SFloat  -> (SBool, [SBool], [SBool])
       * blastSDouble     :: SDouble -> (SBool, [SBool], [SBool])

  * MathSAT backend: Use the SMTLib interpretation of fp.min/fp.max by passing the
    "-theory.fp.minmax_zero_mode=4" argument explicitly.

  * Fix a bug in hash-consing of floating-point constants, where we were confusing +0 and
    -0 since we were using them as keys into the map though they compare equal. We now
    explicitly keep track of the negative-zero status to make sure this confusion does
    not arise. Note that this bug only exhibited itself in rare occurrences of both
    constants being present in a benchmark; a true corner case. Note that @NaN@ values
    are also interesting in this context: Since NaN /= NaN, we never hash-cons floating
    point constants that have the value NaN. But that is actually OK; it is a bit wasteful
    in case you have a lot of NaN constants around, but there is no soundness issue: We
    just waste a little bit of space.

  * Remove the functions `allSatWithAny` and `allSatWithAll`. These two variants do *not*
    make sense when run with multiple solvers, as they internally sequentialize the solutions
    due to the nature of `allSat`. Not really needed anyhow; so removed. The variants
    `satWithAny/All` and `proveWithAny/All` are still available.

  * Export SMTLibVersion from the library, forgotten export needed by Cryptol. Thanks to Adam
    Foltzer for the patch.

  * Slightly modify model-outputs so the variables are aligned vertically. (Only matters
    if we have model-variable names that are of differing length.)

  * Move to Travis-CI "docker" based infrastructure for builds

  * Enable local builds to use the Herbie plugin. Currently SBV does not have any
    expressions that can benefit from Herbie, but it is nice to have this support in general.

### Version 5.0, 2015-09-22

  * Note: This is a backwards-compatibility breaking release, see below for details.

  * SBV now requires GHC 7.10.1 or newer to be compiled, taking advantage of newer features/bug-fixes
    in GHC. If you really need SBV to compile with older GHCs, please get in touch.

  * SBV no longer supports SMTLib1. We now exclusively use SMTLib2 for communicating with backend
    solvers. Strictly speaking, this means some loss in functionality: Uninterpreted-function models
    that we supported via Yices-1 are no longer available. In practice this facility was not really
    used, and required a very old version of Yices that was no longer supported by SRI and has
    lacked in other features. So, in reality this change should hardly matter for end-users.

  * Added function `label`, which is useful in emitting comments around expressions. It is essentially
    a no-op, but does generate a comment with the given text in the SMT-Lib and C output, for diagnostic
    purposes.

  * Added `sFromIntegral`: Conversions from all integral types (SInteger, SWord/SInts) between
    each other. Similar to the `fromIntegral` function of Haskell. These generate simple casts when
    used in code-generation to C, and thus are very efficient.

  * SBV no longer supports the functions sBranch/sAssert, as we realized these functions can cause
    soundness issues under certain conditions. While the triggering scenarios are not common use-cases
    for these functions, we are opting for safety, and thus removing support. See
    http://github.com/LeventErkok/sbv/issues/180 for details; and see below for the new function
    'isSatisfiableInCurrentPath'.

  * A new function 'isSatisfiableInCurrentPath' is added, which checks for satisfiability during a
    symbolic simulation run. This function can be used as the basis of sBranch/sAssert like functionality
    if needed. The difference is that this is a much lower level call, and also exposes the fact that
    the result is in the 'Symbolic' monad (which avoids the soundness issue). Of course, the new type
    makes it less useful as it will not be a drop-in replacement for if-then-else like structure. Intended
    to be used by tools built on top of SBV, as opposed to end-users.

  * SBV no longer implements the 'SignCast' class, as its functionality is replaced by the 'sFromIntegral'
    function. Programs using the functions 'signCast' and 'unsignCast' should simply replace both
    with calls to 'sFromIntegral'. (Note that extra type-annotations might be necessary, similar to
    the uses of the 'fromIntegral' function in Haskell.)

  * Backend solver related changes:

       * Yices: Upgraded to work with Yices release 2.4.1. Note that earlier versions of Yices
         are *not* supported.

       * Boolector: Upgraded to work with new Boolector release 2.0.7. Note that earlier versions
         of Boolector are *not* supported.

       * MathSAT: Upgraded to work with latest release 5.3.7. Note that earlier versions of MathSAT
         are *not* supported (due to a buffering issue in MathSAT itself.)

       * MathSAT: Enabled floating-point support in MathSAT.

  * New examples:

       * Add Data.SBV.Examples.Puzzles.Birthday, which solves the Cheryl-Birthday problem that
         went viral in April 2015. Turns out really easy to solve for SMT, but the formalization
         of the problem is still interesting as an exercise in formal reasoning.

       * Add Data.SBV.Examples.Puzzles.SendMoreMoney, which solves the classic send + more = money
         problem. Really a trivial example, but included since it is pretty much the hello-world for
         basic constraint solving.

       * Add Data.SBV.Examples.Puzzles.Fish, which solves a typical logic puzzle; finding the unique
         solution to a set of assertions made about a bunch of people, their pets, beverage choices,
         etc. Not particularly interesting, but could be fun to play around with for modeling purposes.

       * Add Data.SBV.Examples.BitPrecise.MultMask, which demonstrates the use of the bitvector
         solver to an interesting bit-shuffling problem.

  * Rework floating-point arithmetic, and add missing floating-point operations:

      * fpRem            : remainder
      * fpRoundToIntegral: truncating round
      * fpMin            : min
      * fpMax            : max
      * fpIsEqualObject  : FP equality as object (i.e., NaN equals NaN, +0 does not equal -0, etc.)

    This brings SBV up-to par with everything supported by the SMT-Lib FP theory.

  * Add the IEEEFloatConvertable class, which provides conversions to/from Floats and other types. (i.e.,
    value conversions from all other types to Floats and Doubles; and back.)

  * Add SWord32/SWord64 to/from SFloat/SDouble conversions, as bit-pattern reinterpretation; using the
    IEEE754 interchange format. The functions are: sWord32AsSFloat, sWord64AsSDouble, sFloatAsSWord32,
    sDoubleAsSWord64. Note that the sWord32AsSFloat and sWord64ToSDouble are regular functions, but
    sFloatToSWord32 and sDoubleToSWord64 are "relations", since NaN values are not uniquely convertible.

  * Add 'sExtractBits', which takes a list of indices to extract bits from, essentially
    equivalent to 'map sTestBit'.

  * Rename a set of symbolic functions for consistency. Here are the old/new names:

     * sbvTestBit               --> sTestBit
     * sbvPopCount              --> sPopCount
     * sbvShiftLeft             --> sShiftLeft
     * sbvShiftRight            --> sShiftRight
     * sbvRotateLeft            --> sRotateLeft
     * sbvRotateRight           --> sRotateRight
     * sbvSignedShiftArithRight --> sSignedShiftArithRight

  * Rename all FP recognizers to be in sync with FP operations. Here are the old/new names:

     * isNormalFP       --> fpIsNormal
     * isSubnormalFP    --> fpIsSubnormal
     * isZeroFP         --> fpIsZero
     * isInfiniteFP     --> fpIsInfinite
     * isNaNFP          --> fpIsNaN
     * isNegativeFP     --> fpIsNegative
     * isPositiveFP     --> fpIsPositive
     * isNegativeZeroFP --> fpIsNegativeZero
     * isPositiveZeroFP --> fpIsPositiveZero
     * isPointFP        --> fpIsPoint

  * Lots of other work around floating-point, test cases, reorg, etc.

  * Introduce shorter variants for rounding modes: sRNE, sRNA, sRTP, sRTN, sRTZ;
    aliases for sRoundNearestTiesToEven, sRoundNearestTiesToAway, sRoundTowardPositive,
    sRoundTowardNegative, and sRoundTowardZero; respectively.

### Version 4.4, 2015-04-13

  * Hook-up crackNum package; so counter-examples involving floats and
    doubles can be printed in detail when the printBase is chosen to be
    2 or 16. (With base 10, we still get the simple output.)

      ```
      Prelude Data.SBV> satWith z3{printBase=2} $ \x -> x .== (2::SFloat)
      Satisfiable. Model:
        s0 = 2.0 :: Float
                        3  2          1         0
                        1 09876543 21098765432109876543210
                        S ---E8--- ----------F23----------
                Binary: 0 10000000 00000000000000000000000
                   Hex: 4000 0000
             Precision: SP
                  Sign: Positive
              Exponent: 1 (Stored: 128, Bias: 127)
                 Value: +2.0 (NORMAL)
      ```

  * Change how we print type info; for models instead of SType just print Type (i.e.,
    for SWord8, instead print Word8) which makes more sense and is more consistent.
    This change should be mostly relevant as how we see the counter-example output.

  * Fix long standing bug #75, where we now support arrays with Boolean source/targets.
    This is not a very commonly used case, but by letting the solver pick the logic,
    we now allow arrays to be uniformly supported.

### Version 4.3, 2015-04-10

  * Introduce Data.SBV.Dynamic, by Brian Huffman. This is mostly an internal
    reorg of the SBV codebase, and end-users should not be impacted by the
    changes. The introduction of the Dynamic SBV variant (i.e., one that does
    not mandate a phantom type as in `SBV Word8` etc. allows library writers
    more flexibility as they deal with arbitrary bit-vector sizes. The main
    customer of these changes are the Cryptol language and the associated
    toolset, but other developers building on top of SBV can find it useful
    as well. NB: The "strongly-typed" aspect of SBV is still the main way
    end-users should interact with SBV, and nothing changed in that respect!

  * Add symbolic variants of floating-point rounding-modes for convenience

  * Rename toSReal to sIntegerToSReal, which captures the intent more clearly

  * Code clean-up: remove mbMinBound/mbMaxBound thus allowing less calls to
    unliteral. Contributed by Brian Huffman.

  * Introduce FP conversion functions:

       * Between SReal and SFloat/SDouble
           * fpToSReal
           * sRealToSFloat
           * sRealToSDouble
       * Between SWord32 and SFloat
           * sWord32ToSFloat
           * sFloatToSWord32
       * Between SWord64 and SDouble. (Relational, due to non-unique NaNs)
           * sWord64ToSDouble
       * sDoubleToSWord64
       * From float to sign/exponent/mantissa fields: (Relational, due to non-unique NaNs)
           * blastSFloat
           * blastSDouble

  * Rework floating point classifiers. Remove isSNaN and isFPPoint (both renamed),
    and add the following new recognizers:

       * isNormalFP
       * isSubnormalFP
       * isZeroFP
       * isInfiniteFP
       * isNaNFP
       * isNegativeFP
       * isPositiveFP
       * isNegativeZeroFP
       * isPositiveZeroFP
       * isPointFP (corresponds to a real number, i.e., neither NaN nor infinity)

  * Re-implement sbvTestBit, by Brian Huffman. This version is much faster at large
    word sizes, as it avoids the costly mask generation.

  * Code changes to suppress warnings with GHC7.10. General clean-up.

### Version 4.2, 2015-03-17

  * Add exponentiation (.^). Thanks to Daniel Wagner for contributing the code!

  * Better handling of SBV_$SOLVER_OPTIONS, in particular keeping track of
    proper quoting in environment variables. Thanks to Adam Foltzer for
    the patch!

  * Silence some hlint/ghci warnings. Thanks to Trevor Elliott for the patch!

  * Haddock documentation fixes, improvements, etc.

  * Change ABC default option string to %blast; "&sweep -C 5000; &syn4; &cec -s -m -C 2000"
    which seems to give good results. Use SBV_ABC_OPTIONS environment variable (or
    via abc.rc file and a combination of SBV_ABC_OPTIONS) to experiment.

### Version 4.1, 2015-03-06

  * Add support for the ABC solver from Berkeley. Thanks to Adam Foltzer
    for the required infrastructure! See: https://github.com/berkeley-abc/abc
    And Alan Mishchenko for adding infrastructure to ABC to work with SBV.

  * Upgrade the Boolector connection to use a SMT-Lib2 based interaction. NB. You
    need at least Boolector 2.0.6 installed!

  * Tracking changes in the SMT-Lib floating-point theory. If you are
    using symbolic floating-point types (i.e., SFloat and SDouble), then
    you should upgrade to this version and also get a very latest (unstable)
    Z3 release. See https://smt-lib.org/theories-FloatingPoint.shtml
    for details.

  * Introduce a new class, 'RoundingFloat', which supports floating-point
    operations with arbitrary rounding-modes. Note that Haskell only allows
    RoundNearestTiesToAway, but with SBV, we get all 5 IEEE754 rounding-modes
    and all the basic operations ('fpAdd', 'fpMul', 'fpDiv', etc.) with these
    modes.

  * Allow Floating-Point RoundingMode to be symbolic as well

  * Improve the example `Data/SBV/Examples/Misc/Floating.hs` to include
    rounding-mode based addition example.

  * Changes required to make SBV compile with GHC 7.10; mostly around instance
    NFData declarations. Thanks to Iavor Diatchki for the patch.

  * Export a few extra symbols from the Internals module (mainly for
    Cryptol usage.)

### Version 4.0, 2015-01-22

This release mainly contains contributions from Brian Huffman, allowing
end-users to define new symbolic types, such as Word4, that SBV does not
natively support. When GHC gets type-level literals, we shall most likely
incorporate arbitrary bit-sized vectors and ints using this mechanism,
but in the interim, this release provides a means for the users to introduce
individual instances.

  * Modifications to support arbitrary bit-sized vectors;
    These changes have been contributed by Brian Huffman
    of Galois. Thanks Brian.
  * A new example `Data/SBV/Examples/Misc/Word4.hs` showing
    how users can add new symbolic types.
  * Support for rotate-left/rotate-right with variable
    rotation amounts. (From Brian Huffman.)

### Version 3.5, 2015-01-15

This release is mainly adding support for enumerated types in Haskell being
translated to their symbolic counterparts; instead of going completely
uninterpreted.

  * Keep track of data-type details for uninterpreted sorts.
  * Rework the U2Bridge example to use enumerated types.
  * The "Uninterpreted" name no longer makes sense with this change, so
    rework the relevant names to ensure proper internal naming.
  * Add Data/SBV/Examples/Misc/Enumerate.hs as an example for demonstrating
    how enumerations are translated.
  * Fix a long-standing bug in the implementation of select when
    translated as SMT-Lib tables. (Github issue #103.) Thanks to
    Brian Huffman for reporting.

### Version 3.4, 2014-12-21

  * This release is mainly addressing floating-point changes in SMT-Lib.

      * Track changes in the QF_FPA logic standard; new constants and alike. If you are
        using the floating-point logic, then you need a relatively new version of Z3
        installed (4.3.3 or newer).

      * Add unary-negation as an explicit operator. Previously, we merely used the "0-x"
        semantics; but with floating point, this does not hold as 0-0 is 0, and is not -0!
        (Note that negative-zero is a valid floating point value, that is different than
        positive-zero; yet it compares equal to it. Sigh..)

      * Similarly, add abs as a native method; to make sure we map it to fp.abs for
        floating point values.

      * Test suite improvements

### Version 3.3, 2014-12-05

  * Implement 'safe' and 'safeWith', which statically determine all calls to 'sAssert'
    being safe to execute. This way, users can pepper their programs with liberal
    calls to 'sAssert' and check they are all safe in one go without further worry.

  * Robustify the interface to external solvers, by making sure we catch cases where
    the external solver might exist but not be runnable (library dependency missing,
    for example). It is impossible to be absolutely foolproof, but we now catch a
    few more cases and fail gracefully.

### Version 3.2, 2014-11-18

  * Implement 'sAssert'. This adds conditional symbolic simulation, by ensuring arbitrary
    boolean conditions hold during simulation; similar to ASSERT calls in other languages.
    Note that failures will be detected at symbolic-simulation time, i.e., each assert will
    generate a call to the external solver to ensure that the condition is never violated.
    If violation is possible the user will get an error, indicating the failure conditions.

  * Also implement 'sAssertCont' which allows for a programmatic way to extract/display results
    for consumers of 'sAssert'. While the latter simply calls 'error' in case of an assertion
    violation, the 'sAssertCont' variant takes a continuation which can be used to program
    how the results should be interpreted/displayed. (This is useful for libraries built on top of
    SBV.) Note that the type of the continuation is such that execution should still stop, i.e.,
    once an assertion violation is detected, symbolic simulation will never continue.

  * Rework/simplify the 'Mergeable' class to make sure 'sBranch' is sufficiently lazy
    in case of structural merges. The original implementation was only
    lazy at the Word instance, but not at lists/tuples etc. Thanks to Brian Huffman
    for reporting this bug.

  * Add a few constant-folding optimizations for 'sDiv' and 'sRem'

  * Boolector: Modify output parser to conform to the new Boolector output format. This
    means that you need at least v2.0.0 of Boolector installed if you want to use that
    particular solver.

  * Fix long-standing translation bug regarding boolean Ord class comparisons. (i.e.,
    'False > True' etc.) While Haskell allows for this, SMT-Lib does not; and hence
    we have to be careful in translating. Thanks to Brian Huffman for reporting.

  * C code generation: Correctly translate square-root and fusedMA functions to C.

### Version 3.1, 2014-07-12

 New features/bug-fixes in v3.1:

 * Using multiple-SMT solvers in parallel:
      * Added functions that let the user run multiple solvers, using asynchronous
        threads. All results can be obtained (proveWithAll, proveWithAny, satWithAll),
        or SBV can return the fastest result (satWithAny, allSatWithAll, allSatWithAny).
        These functions are good for playing with multiple-solvers, especially on
        machines with multiple-cores.
      * Add function: sbvAvailableSolvers; which returns the list of solvers currently
        available, as installed on the machine we are running. (Not the list that SBV
        supports, but those that are actually available at run-time.) This function
        is useful with the multi-solve API.
 * Implement sBranch:
      * sBranch is a variant of 'ite' that consults the external
        SMT solver to see if a given branch condition is satisfiable
        before evaluating it. This can make certain otherwise recursive
        and thus not-symbolically-terminating inputs amenable to symbolic
        simulation, if termination can be established this way. Needless
        to say, this problem is always decidable as far as SBV programs
        are concerned, but it does not mean the decision procedure is cheap!
        Use with care.
      * sBranchTimeOut config parameter can be used to curtail long runs when
        sBranch is used. Of course, if time-out happens, SBV will
        assume the branch is feasible, in which case symbolic-termination
        may come back to bite you.)
 * New API:
      * Add predicate 'isSNaN' which allows testing 'SFloat'/'SDouble' values
        for nan-ness. This is similar to the Prelude function 'isNaN', except
        the Prelude version requires a RealFrac instance, which unfortunately is
        not currently implementable for cases. (Requires trigonometric functions etc.)
        Thus, we provide 'isSNaN' separately (along with the already existing
        'isFPPoint') to simplify reasoning with floating-point.
 * Examples:
     * Add Data/SBV/Examples/Misc/SBranch.hs, to illustrate the use of sBranch.
 * Bug fixes:
     * Fix pipe-blocking issue, which exhibited itself in the presence of
       large numbers of variables (> 10K or so). See github issue #86. Thanks
       to Philipp Meyer for the fine report.
 * Misc:
     * Add missing SFloat/SDouble instances for SatModel class
     * Explicitly support KBool as a kind, separating it from `KUnbounded False 1`.
       Thanks to Brian Huffman for contributing the changes. This should have no
       user-visible impact, but comes in handy for internal reasons.

### Version 3.0, 2014-02-16

 * Support for floating-point numbers:
      * Preliminary support for IEEE-floating point arithmetic, introducing
        the types `SFloat` and `SDouble`. The support is still quite new,
        and Z3 is the only solver that currently features a solver for
        this logic. Likely to have bugs, both at the SBV level, and at the
        Z3 level; so any bug reports are welcome!
 * New backend solvers:
      * SBV now supports MathSAT from Fondazione Bruno Kessler and
        DISI-University of Trento. See: http://mathsat.fbk.eu/
 * Support all-sat calls in the presence of uninterpreted sorts:
      * Implement better support for `allSat` in the presence of uninterpreted
        sorts. Previously, SBV simply rejected running `allSat` queries
        in the presence of uninterpreted sorts, since it was not possible
        to generate a refuting model. The model returned by the SMT solver
        is simply not usable, since it names constants that is not visible
        in a subsequent run. Eric Seidel came up with the idea that we can
        actually compute equivalence classes based on a produced model, and
        assert the constraint that the new model should disallow the previously
        found equivalence classes instead. The idea seems to work well
        in practice, and there is also an example program demonstrating
        the functionality: Examples/Uninterpreted/UISortAllSat.hs
 * Programmable model extraction improvements:
      * Add functions `getModelDictionary` and `getModelDictionaries`, which
        provide low-level access to models returned from SMT solvers. Former
        for `sat` and `prove` calls, latter for `allSat` calls. Together with
        the exported utils from the `Data.SBV.Internals` module, this should
        allow for expert users to dissect the models returned and do fancier
        programming on top of SBV.
      * Add `getModelValue`, `getModelValues`, `getModelUninterpretedValue`, and
        `getModelUninterpretedValues`; which further aid in model value
        extraction.
 * Other:
      * Allow users to specify the SMT-Lib logic to use, if necessary. SBV will
        still pick the logic automatically, but users can now override that choice.
        Comes in handy when playing with custom logics.
 * Bug fixes:
      * Address allsat-laziness issue (#78 in github issue tracker). Essentially,
        simplify how all-sat is called so we can avoid calling the solver for
        solutions that are not needed. Thanks to Eric Seidel for reporting.
 * Examples:
      * Add Data/SBV/Examples/Misc/ModelExtract.hs as a simple example for
        programmable model extraction and usage.
      * Add Data/SBV/Examples/Misc/Floating.hs for some FP examples.
      * Use the AUFLIA logic in Examples.Existentials.Diophantine which helps
        z3 complete the proof quickly. (The BV logics take too long for this problem.)

### Version 2.10, 2013-03-22

 * Add support for the Boolector SMT solver
    * See: https://boolector.github.io
    * Use `import Data.SBV.Bridge.Boolector` to use Boolector from SBV
    * Boolector supports QF_BV (with an without arrays). In the last
      SMT-Lib competition it won both bit-vector categories. It is definitely
      worth trying it out for bitvector problems.
 * Changes to the library:
    * Generalize types of `allDifferent` and `allEqual` to take
      arbitrary EqSymbolic values. (Previously was just over SBV values.)
    * Add `inRange` predicate, which checks if a value is bounded within
      two others.
    * Add `sElem` predicate, which checks for symbolic membership
    * Add `fullAdder`: Returns the carry-over as a separate boolean bit.
    * Add `fullMultiplier`: Returns both the lower and higher bits resulting
      from  multiplication.
    * Use the SMT-Lib Bool sort to represent SBool, instead of bit-vectors of length 1.
      While this is an under-the-hood mechanism that should be user-transparent, it
      turns out that one can no longer write axioms that return booleans in a direct
      way due to this translation. This change makes it easier to write axioms that
      utilize booleans as there is now a 1-to-1 match. (Suggested by Thomas DuBuisson.)
 * Solvers changes:
    * Z3: Update to the new parameter naming schema of Z3. This implies that
      you need to have a really recent version of Z3 installed, something
      in the Z3-4.3 series.
 * Examples:
    * Add Examples/Uninterpreted/Shannon.hs: Demonstrating Shannon expansion,
      boolean derivatives, etc.
 * Bug-fixes:
    * Gracefully handle the case if the backend-SMT solver does not put anything
      in stdout. (Reported by Thomas DuBuisson.)
    * Handle uninterpreted sort values, if they happen to be only created via
      function calls, as opposed to being inputs. (Reported by Thomas DuBuisson.)

### Version 2.9, 2013-01-02

  * Add support for the CVC4 SMT solver from Stanford: <https://cvc4.github.io/>
    NB. Z3 remains the default solver for SBV. To use CVC4, use the
    *With variants of the interface (i.e., proveWith, satWith, ..)
    by passing cvc4 as the solver argument. (Similarly, use 'yices'
    as the argument for the *With functions for invoking yices.)
  * Latest release of Yices calls the SMT-Lib based solver executable
    yices-smt. Updated the default value of the executable to have this
    name for ease of use.
  * Add an extra boolean flag to compileToSMTLib and generateSMTBenchmarks
    functions to control if the translation should keep the query as is
    (for SAT cases), or negate it (for PROVE cases). Previously, this value
    was hard-coded to do the PROVE case only.
  * Add bridge modules, to simplify use of different solvers. You can now say:

          import Data.SBV.Bridge.CVC4
          import Data.SBV.Bridge.Yices
          import Data.SBV.Bridge.Z3

    to pick the appropriate default solver. if you simply 'import Data.SBV', then
    you will get the default SMT solver, which is currently Z3. The value
    'defaultSMTSolver' refers to z3 (currently), and 'sbvCurrentSolver' refers
    to the chosen solver as determined by the imported module. (The latter is
    useful for modifying options to the SMT solver in an solver-agnostic way.)
  * Various improvements to Z3 model parsing routines.

### Version 2.8, 2012-11-29

  * Rename the SNum class to SIntegral, and make it index over regular
    types. This makes it much more useful, simplifying coding of
    polymorphic symbolic functions over integral types, which is
    the common case.
  * Add the functions:
  * sbvShiftLeft
  * sbvShiftRight
    which can accommodate unsigned symbolic shift amounts. Note that
    one cannot use the Haskell shiftL/shiftR functions from the Bits class since
    they are hard-wired to take 'Int' values as the shift amounts only.
  * Add a new function 'sbvArithShiftRight', which is the same as
    a shift-right, except it uses the MSB of the input as the bit to fill
    in (instead of always filling in with 0 bits). Note that this is
    the same as shiftRight for signed values, but differs from a shiftRight
    when the input is unsigned. (There is no Haskell analogue of this
    function, as Haskell shiftR is always arithmetic for signed
    types and logical for unsigned ones.) This variant is designed for
    use cases when one uses the underlying unsigned SMT-Lib representation
    to implement custom signed operations, for instance.
  * Several typo fixes.

### Version 2.7, 2012-10-21

  * Add missing QuickCheck instance for SReal
  * When dealing with concrete SReals, make sure to operate
    only on exact algebraic reals on the Haskell side, leaving
    true algebraic reals (i.e., those that are roots of polynomials
    that cannot be expressed as a rational) symbolic. This avoids
    issues with functions that we cannot implement directly on
    the Haskell side, like exact square-roots.
  * Documentation tweaks, typo fixes etc.
  * Rename BVDivisible class to SDivisible; since SInteger
    is also an instance of this class, and SDivisible is a
    more appropriate name to start with. Also add sQuot and sRem
    methods; along with sDivMod, sDiv, and sMod, with usual
    semantics.
  * Improve test suite, adding many constant-folding tests
    and start using cabal based tests (--enable-tests option.)

### Versions 2.4, 2.5, and 2.6: Around mid October 2012

  * Workaround issues related hackage compilation, in particular to the
    problem with the new containers package release, which does provide
    an NFData instance for sequences.
  * Add explicit Num requirements when necessary, as the Bits class
    no longer does this.
  * Remove dependency on the hackage package strict-concurrency, as
    hackage can no longer compile it due to some dependency mismatch.
  * Add forgotten Real class instance for the type 'AlgReal'
  * Stop putting bounds on hackage dependencies, as they cause
    more trouble then they actually help.

### Version 2.3, 2012-07-20

  * Maintenance release, no new features.
  * Tweak cabal dependencies to avoid using packages that are newer
    than those that come with ghc-7.4.2.

### Version 2.2, 2012-07-17

  * Maintenance release, no new features.
  * Update cabal dependencies, in particular fix the
    regression with respect to latest version of the
    containers package.

### Version 2.1, 2012-05-24

 * Library:
    * Add support for uninterpreted sorts, together with user defined
      domain axioms. See Data.SBV.Examples.Uninterpreted.Sort
      and Data.SBV.Examples.Uninterpreted.Deduce for basic examples of
      this feature.
    * Add support for C code-generation with SReals. The user picks
      one of 3 possible C types for the SReal type: CgFloat, CgDouble
      or CgLongDouble, using the function cgSRealType. Naturally, the
      resulting C program will suffer a loss of precision, as it will
      be subject to IEE-754 rounding as implied by the underlying type.
    * Add toSReal :: SInteger -> SReal, which can be used to promote
      symbolic integers to reals. Comes handy in mixed integer/real
      computations.
 * Examples:
    * Recast the dog-cat-mouse example to use the solver over reals.
    * Add Data.SBV.Examples.Uninterpreted.Sort, and
           Data.SBV.Examples.Uninterpreted.Deduce
      for illustrating uninterpreted sorts and axioms.

### Version 2.0, 2012-05-10

  This is a major release of SBV, adding support for symbolic algebraic reals: SReal.
  See http://en.wikipedia.org/wiki/Algebraic_number for details. In brief, algebraic
  reals are solutions to univariate polynomials with rational coefficients. The arithmetic
  on algebraic reals is precise, with no approximation errors. Note that algebraic reals
  are a proper subset of all reals, in particular transcendental numbers are not
  representable in this way. (For instance, "sqrt 2" is algebraic, but pi, e are not.)
  However, algebraic reals is a superset of rationals, so SBV now also supports symbolic
  rationals as well.

  You *should* use Z3 v4.0 when working with real numbers. While the interface will
  work with older versions of Z3 (or other SMT solvers in general), it uses Z3
  root-obj construct to retrieve and query algebraic reals.

  While SReal values have infinite precision, printing such values is not trivial since
  we might need an infinite number of digits if the result happens to be irrational. The
  user controls printing precision, by specifying how many digits after the decimal point
  should be printed. The default number of decimal digits to print is 10. (See the
  'printRealPrec' field of SMT-solver configuration.)

  The acronym SBV used to stand for Symbolic Bit Vectors. However, SBV has grown beyond
  bit-vectors, especially with the addition of support for SInteger and SReal types and
  other code-generation utilities. Therefore, "SMT Based Verification" is now a better fit
  for the expansion of the acronym SBV.

  Other notable changes in the library:

  * Add functions s[TYPE] and s[TYPE]s for each symbolic type we support (i.e.,
    sBool, sBools, sWord8, sWord8s, etc.), to create symbolic variables of the
    right kind.  Strictly speaking these are just synonyms for 'free'
    and 'mapM free' (plural versions), so they are not adding any additional
    power. Except, they are specialized at their respective types, and might be
    easier to remember.
  * Add function solve, which is merely a synonym for (return . bAnd), but
    it simplifies expressing problems.
  * Add class SNum, which simplifies writing polymorphic code over symbolic values
  * Increase haddock coverage metrics
  * Major code refactoring around symbolic kinds
  * SMTLib2: Emit ":produce-models" call before setting the logic, as required
    by the SMT-Lib2 standard. [Patch provided by arrowdodger on github, thanks!]

  Bugs fixed:

   * [Performance] Use a much simpler default definition for "select": While the
     older version (based on binary search on the bits of the indexer) was correct,
     it created unnecessarily big expressions. Since SBV does not have a notion
     of concrete subwords, the binary-search trick was not bringing any advantage
     in any case. Instead, we now simply use a linear walk over the elements.

  Examples:

   * Change dog-cat-mouse example to use SInteger for the counts
   * Add merge-sort example: Data.SBV.Examples.BitPrecise.MergeSort
   * Add diophantine solver example: Data.SBV.Examples.Existentials.Diophantine

### Version 1.4, 2012-05-10

   * Interim release for test purposes

### Version 1.3, 2012-02-25

  * Workaround cabal/hackage issue, functionally the same as release
    1.2 below

### Version 1.2, 2012-02-25

 Library:

  * Add a hook so users can add custom script segments for SMT solvers. The new
    "solverTweaks" field in the SMTConfig data-type can be used for this purpose.
    As a consequence, mixed Integer/BV problems can cause soundness issues in Z3
    and does in SBV. Unfortunately, it is too severe for SBV to add the workaround
    option, as it slows down the solver as a side effect as well. Thus, we are
    making this optionally available if/when needed. (Note that the work-around
    should not be necessary with Z3 v3.3; which is not released yet.)
  * Other minor clean-up

### Version 1.1, 2012-02-14

 Library:

  * Rename bitValue to sbvTestBit
  * Add sbvPopCount
  * Add a custom implementation of 'popCount' for the Bits class
    instance of SBV (GHC >= 7.4.1 only)
  * Add 'sbvCheckSolverInstallation', which can be used to check
    that the given solver is installed and good to go.
  * Add 'generateSMTBenchmarks', simplifying the generation of
    SMTLib benchmarks for offline sharing.

### Version 1.0, 2012-02-13

 Library:

  * Z3 is now the "default" SMT solver. Yices is still available, but
    has to be specifically selected. (Use satWith, allSatWith, proveWith, etc.)
  * Better handling of the pConstrain probability threshold for test
    case generation and quickCheck purposes.
  * Add 'renderTest', which accompanies 'genTest' to render test
    vectors as Haskell/C/Forte program segments.
  * Add 'expectedValue' which can compute the expected value of
    a symbolic value under the given constraints. Useful for statistical
    analysis and probability computations.
  * When saturating provable values, use forAll_ for proofs and forSome_
    for sat/allSat. (Previously we were always using forAll_, which is
    not incorrect but less intuitive.)
  * add function:
      extractModels :: SatModel a => AllSatResult -> [a]
    which simplifies accessing allSat results greatly.

 Code-generation:

  * add "cgGenerateMakefile" which allows the user to choose if SBV
    should generate a Makefile. (default: True)

 Other

  * Changes to make it compile with GHC 7.4.1.

### Version 0.9.24, 2011-12-28

  Library:

   * Add "forSome," analogous to "forAll." (The name "exists" would've
     been better, but it's already taken.) This is not as useful as
     one might think as forAll and forSome do not nest, as an inner
     application of one pushes its argument to a Predicate, making
     the outer one useless, but it is nonetheless useful by itself.
   * Add a "Modelable" class, which simplifies model extraction.
   * Add support for quick-check at the "Symbolic SBool" level. Previously
     SBV only allowed functions returning SBool to be quick-checked, which
     forced a certain style of coding. In particular with the addition
     of quantifiers, the new coding style mostly puts the top-level
     expressions in the Symbolic monad, which were not quick-checkable
     before. With new support, the quickCheck, prove, sat, and allSat
     commands are all interchangeable with obvious meanings.
   * Add support for concrete test case generation, see the genTest function.
   * Improve optimize routines and add support for iterative optimization.
   * Add "constrain", simplifying conjunctive constraints, especially
     useful for adding constraints at variable generation time via
     forall/exists. Note that the interpretation of such constraints
     is different for genTest and quickCheck functions, where constraints
     will be used for appropriately filtering acceptable test values
     in those two cases.
   * Add "pConstrain", which probabilistically adds constraints. This
     is useful for quickCheck and genTest functions for filtering acceptable
     test values. (Calls to pConstrain will be rejected for sat/prove calls.)
   * Add "isVacuous" which can be used to check that the constraints added
     via constrain are satisfiable. This is useful to prevent vacuous passes,
     i.e., when a proof is not just passing because the constraints imposed
     are inconsistent. (Also added accompanying isVacuousWith.)
   * Add "free" and "free_", analogous to "forall/forall_" and "exists/exists_"
     The difference is that free behaves universally in a proof context, while
     it behaves existentially in a sat context. This allows us to express
     properties more succinctly, since the intended semantics is usually this
     way depending on the context. (i.e., in a proof, we want our variables
     universal, in a sat call existential.) Of course, exists/forall are still
     available when mixed quantifiers are needed, or when the user wants to
     be explicit about the quantifiers.

  Examples

   * Add Data/SBV/Examples/Puzzles/Coins.hs. (Shows the usage of "constrain".)

  Dependencies

   * Bump up random package dependency to 1.0.1.1 (from 1.0.0.2)

  Internal

   * Major reorganization of files to and build infrastructure to
     decrease build times and better layout
   * Get rid of custom Setup.hs, just use simple build. The extra work
     was not worth the complexity.

### Version 0.9.23, 2011-12-05

  Library:

   * Add support for SInteger, the type of signed unbounded integer
     values. SBV can now prove theorems about unbounded numbers,
     following the semantics of Haskell Integer type. (Requires z3 to
     be used as the backend solver.)
   * Add functions 'optimize', 'maximize', and 'minimize' that can
     be used to find optimal solutions to given constraints with
     respect to a given cost function.
   * Add 'cgUninterpret', which simplifies code generation when we want
     to use an alternate definition in the target language (i.e., C). This
     is important for efficient code generation, when we want to
     take advantage of native libraries available in the target platform.

  Other:

   * Change getModel to return a tuple in the success case, where
     the first component is a boolean indicating whether the model
     is "potential." This is used to indicate that the solver
     actually returned "unknown" for the problem and the model
     might therefore be bogus. Note that we did not need this before
     since we only supported bounded bit-vectors, which has a decidable
     theory. With the addition of unbounded Integers and quantifiers, the
     solvers can now return unknown. This should still be rare in practice,
     but can happen with the use of non-linear constructs. (i.e.,
     multiplication of two variables.)

### Version 0.9.22, 2011-11-13

  The major change in this release is the support for quantifiers. The
  SBV library *no* longer assumes all variables are universals in a proof,
  (and correspondingly existential in a sat) call. Instead, the user
  marks free-variables appropriately using forall/exists functions, and the
  solver translates them accordingly. Note that this is a non-backwards
  compatible change in sat calls, as the semantics of formulas is essentially
  changing. While this is unfortunate, it is more uniform and simpler to understand
  in general.

  This release also adds support for the Z3 solver, which is the main
  SMT-solver used for solving formulas involving quantifiers. More formally,
  we use the new AUFBV/ABV/UFBV logics when quantifiers are involved. Also,
  the communication with Z3 is now done via SMT-Lib2 format. Eventually
  the SMTLib1 connection will be severed.

  The other main change is the support for C code generation with
  uninterpreted functions enabling users to interface with external
  C functions defined elsewhere. See below for details.

  Other changes:

  Code:

   * Change getModel, so it returns an Either value to indicate
     something went wrong; instead of throwing an error
   * Add support for computing CRCs directly (without needing
     polynomial division).

  Code generation:

   * Add "cgGenerateDriver" function, which can be used to turn
     on/off driver program generation. Default is to generate
     a driver. (Issue "cgGenerateDriver False" to skip the driver.)
     For a library, a driver will be generated if any of the
     constituent parts has a driver. Otherwise it will be skipped.
   * Fix a bug in C code generation where "Not" over booleans were
     incorrectly getting translated due to need for masking.
   * Add support for compilation with uninterpreted functions. Users
     can now specify the corresponding C code and SBV will simply
     call the "native" functions instead of generating it. This
     enables interfacing with other C programs. See the functions:
     cgAddPrototype, cgAddDecl, cgAddLDFlags

  Examples:

   * Add CRC polynomial generation example via existentials
   * Add USB CRC code generation example, both via polynomials and using the internal CRC functionality

### Version 0.9.21, 2011-08-05

 Code generation:

  * Allow for inclusion of user makefiles
  * Allow for CCFLAGS to be set by the user
  * Other minor clean-up

### Version 0.9.20, 2011-06-05

  Regression on 0.9.19; add missing file to cabal

### Version 0.9.19, 2011-06-05


  * Add SignCast class for conversion between signed/unsigned
    quantities for same-sized bit-vectors
  * Add full-binary trees that can be indexed symbolically (STree). The
    advantage of this type is that the reads and writes take
    logarithmic time. Suitable for implementing faster symbolic look-up.
  * Expose HasSignAndSize class through Data.SBV.Internals
  * Many minor improvements, file re-orgs

Examples:

  * Add sentence-counting example
  * Add an implementation of RC4

### Version 0.9.18, 2011-04-07

Code:

  * Re-engineer code-generation, and compilation to C.
    In particular, allow arrays of inputs to be specified,
    both as function arguments and output reference values.
  * Add support for generation of generation of C-libraries,
    allowing code generation for a set of functions that
    work together.

Examples:

  * Update code-generation examples to use the new API.
  * Include a library-generation example for doing 128-bit
    AES encryption

### Version 0.9.17, 2011-03-29

Code:

  * Simplify and reorganize the test suite

Examples:

  * Improve AES decryption example, by using
    table-lookups in InvMixColumns.

### Version 0.9.16, 2011-03-28

Code:

  * Further optimizations on Bits instance of SBV

Examples:

  * Add AES algorithm as an example, showing how
    encryption algorithms are particularly suitable
    for use with the code-generator

### Version 0.9.15, 2011-03-24

Bug fixes:

  * Fix rotateL/rotateR instances on concrete
    words. Previous versions was bogus since
    it relied on the Integer instance, which
    does the wrong thing after normalization.
  * Fix conversion of signed numbers from bits,
    previous version did not handle twos
    complement layout correctly

Testing:

  * Add a sleuth of concrete test cases on
    arithmetic to catch bugs. (There are many
    of them, ~30K, but they run quickly.)

### Version 0.9.14, 2011-03-19

  * Re-implement sharing using Stable names, inspired
    by the Data.Reify techniques. This avoids tricks
    with unsafe memory stashing, and hence is safe.
    Thus, issues with respect to CAFs are now resolved.

### Version 0.9.13, 2011-03-16

Bug fixes:

  * Make sure SBool short-cut evaluations are done
    as early as possible, as these help with coding
    recursion-depth based algorithms, when dealing
    with symbolic termination issues.

Examples:

  * Add fibonacci code-generation example, original
    code by Lee Pike.
  * Add a GCD code-generation/verification example

### Version 0.9.12, 2011-03-10

New features:

  * Add support for compilation to C
  * Add a mechanism for offline saving of SMT-Lib files

Bug fixes:

  * Output naming bug, reported by Josef Svenningsson
  * Specification bug in Legatos multiplier example

### Version 0.9.11, 2011-02-16

  * Make ghc-7.0 happy, minor re-org on the cabal file/Setup.hs

### Version 0.9.10, 2011-02-15

  * Integrate commits from Iavor: Generalize SBVs to keep
    track the integer directly without resorting to different
    leaf types
  * Remove the unnecessary CLC instruction from the Legato example
  * More tests

### Version 0.9.9, 2011-01-23

  * Support for user-defined SMT-Lib axioms to be
    specified for uninterpreted constants/functions
  * Move to using doctest style inline tests

### Version 0.9.8, 2011-01-22

  * Better support for uninterpreted-functions
  * Support counter-examples with SArrays
  * Ladner-Fischer scheme example
  * Documentation updates

### Version 0.9.7, 2011-01-18

  * First stable public hackage release

### Versions 0.0.0 - 0.9.6, Mid 2010 through early 2011

  * Basic infrastructure, design exploration
