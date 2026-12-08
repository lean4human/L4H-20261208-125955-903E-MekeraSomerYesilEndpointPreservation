import Mathlib.Algebra.GroupWithZero.Defs

/-- A left or right zero divisor has a nonzero annihilator on at least one side. -/
def mekeraZeroDivisor {S : Type} [Mul S] [Zero S] (x : S) : Prop :=
  ∃ t : S, t ≠ 0 ∧ (x * t = 0 ∨ t * x = 0)

/-- Both digraphs have the nonzero zero divisors as vertices. -/
def mekeraVertex {S : Type} [Mul S] [Zero S] (x : S) : Prop :=
  x ≠ 0 ∧ mekeraZeroDivisor x

/-- The ordinary zero-divisor digraph of Definition 2.1. -/
def mekeraGammaArc {S : Type} [Mul S] [Zero S] (x y : S) : Prop :=
  mekeraVertex x ∧ mekeraVertex y ∧ x ≠ y ∧ x * y = 0

/-- The annihilator digraph of Definition 4.1, using witnesses on either side. -/
def mekeraAnnihilatorArc {S : Type} [Mul S] [Zero S] (x y : S) : Prop :=
  mekeraVertex x ∧ mekeraVertex y ∧ x ≠ y ∧
    ((∃ t : S, t * (x * y) = 0 ∧ t * x ≠ 0 ∧ t * y ≠ 0) ∨
      (∃ t : S, (x * y) * t = 0 ∧ x * t ≠ 0 ∧ y * t ≠ 0))

def mekeraIsSink {S : Type} (edge : S → S → Prop) (x : S) : Prop :=
  (∀ y, ¬ edge x y) ∧ ∃ y, edge y x

def mekeraIsSource {S : Type} (edge : S → S → Prop) (x : S) : Prop :=
  (∀ y, ¬ edge y x) ∧ ∃ y, edge x y

/-- Every ordinary endpoint remains an endpoint when the zero divisors form a proper subset. -/
def wishpool_target_prop : Prop :=
  ∀ (S : Type) [SemigroupWithZero S], (∃ z : S, ¬ mekeraZeroDivisor z) →
    ∀ x : S, (mekeraIsSink mekeraGammaArc x ∨ mekeraIsSource mekeraGammaArc x) →
      mekeraIsSink mekeraAnnihilatorArc x ∨ mekeraIsSource mekeraAnnihilatorArc x
