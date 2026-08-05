renames = [
    # Actris
    ("Actris/Actris/LinearActris/Sessionlogic", "Actris/Actris/LinearActris/SessionLogic"),
    ("Actris/Actris/LinearActris/Logrel", "Actris/Actris/LinearActris/LogRel"),
    ("Actris/Actris/Logrel", "Actris/Actris/LogRel"),

    # LambdaRust
    ("LambdaRust/LambdaRust/Lang/Lib/Newdelete.lean", "LambdaRust/LambdaRust/Lang/Lib/NewDelete.lean"),
    ("LambdaRust/LambdaRust/Typing/Contcontext.lean", "LambdaRust/LambdaRust/Typing/ContContext.lean"),
    ("LambdaRust/LambdaRust/Typing/Examples/Getx.lean", "LambdaRust/LambdaRust/Typing/Examples/GetX.lean"),
    ("LambdaRust/LambdaRust/Typing/Examples/Initprod.lean", "LambdaRust/LambdaRust/Typing/Examples/InitProd.lean"),
    ("LambdaRust/LambdaRust/Typing/Examples/Lazylft.lean", "LambdaRust/LambdaRust/Typing/Examples/LazyLft.lean"),
    ("LambdaRust/LambdaRust/Typing/Lftcontexts.lean", "LambdaRust/LambdaRust/Typing/LftContexts.lean"),
    ("LambdaRust/LambdaRust/Typing/Lib/Divergingstatic.lean", "LambdaRust/LambdaRust/Typing/Lib/DivergingStatic.lean"),
    ("LambdaRust/LambdaRust/Typing/Lib/Fakeshared.lean", "LambdaRust/LambdaRust/Typing/Lib/FakeShared.lean"),
    ("LambdaRust/LambdaRust/Typing/Lib/Refcell/Refcellcode.lean", "LambdaRust/LambdaRust/Typing/Lib/Refcell/RefcellCode.lean"),
    ("LambdaRust/LambdaRust/Typing/Lib/Refcell/Refcode.lean", "LambdaRust/LambdaRust/Typing/Lib/Refcell/RefCode.lean"),
    ("LambdaRust/LambdaRust/Typing/Lib/Refcell/Refmutcode.lean", "LambdaRust/LambdaRust/Typing/Lib/Refcell/RefmutCode.lean"),
    ("LambdaRust/LambdaRust/Typing/Lib/Rwlock/Rwlockcode.lean", "LambdaRust/LambdaRust/Typing/Lib/Rwlock/RwlockCode.lean"),
    ("LambdaRust/LambdaRust/Typing/Lib/Rwlock/Rwlockreadguardcode.lean", "LambdaRust/LambdaRust/Typing/Lib/Rwlock/RwlockReadGuardCode.lean"),
    ("LambdaRustRust/LambdaRust/Typing/Lib/Rwlock/Rwlockwriteguardcode.lean", "LambdaRust/LambdaRust/Typing/Lib/Rwlock/RwlockWriteGuardCode.lean"),
    ("LambdaRust/LambdaRust/Typing/Lib/Takemut.lean", "LambdaRust/LambdaRust/Typing/Lib/TakeMut.lean"),
    ("LambdaRust/LambdaRust/Typing/Productsplit.lean", "LambdaRust/LambdaRust/Typing/ProductSplit.lean"),
    ("LambdaRust/LambdaRust/Typing/Shrbor.lean", "LambdaRust/LambdaRust/Typing/ShrBor.lean"),
    ("LambdaRust/LambdaRust/Typing/Typecontext.lean", "LambdaRust/LambdaRust/Typing/TypeContext.lean"),
    ("LambdaRust/LambdaRust/Typing/Typesum.lean", "LambdaRust/LambdaRust/Typing/TypeSum.lean"),
    ("LambdaRust/LambdaRust/Typing/Uniqbor.lean", "LambdaRust/LambdaRust/Typing/UniqBor.lean"),

    # LambdaRustLifetimeLogic
    ("LambdaRustLifetimeLogic/LambdaRustLifetimeLogic/Atborrow.lean", "LambdaRustLifetimeLogic/LambdaRustLifetimeLogic/AtBorrow.lean"),
    ("LambdaRustLifetimeLogic/LambdaRustLifetimeLogic/Fracborrow.lean", "LambdaRustLifetimeLogic/LambdaRustLifetimeLogic/FracBorrow.lean"),
    ("LambdaRustLifetimeLogic/LambdaRustLifetimeLogic/Lifetimesig.lean", "LambdaRustLifetimeLogic/LambdaRustLifetimeLogic/LifetimeSig.lean"),
    ("LambdaRustLifetimeLogic/LambdaRustLifetimeLogic/Model/Borrowsep.lean", "LambdaRustLifetimeLogic/LambdaRustLifetimeLogic/Model/BorrowSep.lean"),
    ("LambdaRustLifetimeLogic/LambdaRustLifetimeLogic/Naborrow.lean", "LambdaRustLifetimeLogic/LambdaRustLifetimeLogic/NaBorrow.lean"),
    ("LambdaRustLifetimeLogic/LambdaRustLifetimeLogic/Std/Dumpportingdata.lean", "LambdaRustLifetimeLogic/LambdaRustLifetimeLogic/Std/DumpPortingData.lean"),

    # Simuliris
    ("Simuliris/Simuliris/TreeBorrows/Earlyproofmode.lean", "Simuliris/Simuliris/TreeBorrows/EarlyProofMode.lean"),
    ("Simuliris/Simuliris/TreeBorrows/Examples/Impossible/Reorderreadupunprotec.v.old.impossible", "Simuliris/Simuliris/TreeBorrows/Examples/Impossible/ReorderReadUpUnprotected.v.old.impossible"),
]

for src, dst in renames:
    print(f"git mv {src} {dst}")
