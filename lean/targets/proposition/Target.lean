import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Directed
import Mathlib.Logic.Function.Iterate

/- The definitions follow TrureTuring (Apache-2.0), AgyingiGaba83.lean
   at 780a0667dd08f5c8c192a3aac162200c3af08b9a. -/

open Set

universe u v

/-- The order is the specialization order of the finite directed distance. -/
structure AgyingiGabaProblem83.Space (X : Type u) [PartialOrder X] where
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  zero_iff : ∀ x y, d x y = 0 ↔ x ≤ y
  hyperconvex : ∀ (S : Set (X × ℝ × ℝ)),
    (∀ p ∈ S, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) →
    (∀ p ∈ S, ∀ q ∈ S, d p.1 q.1 ≤ p.2.1 + q.2.2) →
    ∃ z, ∀ p ∈ S, d p.1 z ≤ p.2.1 ∧ d z p.1 ≤ p.2.2

variable {X : Type u} [PartialOrder X] (Q : AgyingiGabaProblem83.Space X)

def AgyingiGabaProblem83.Space.Bounded (S : Set X) : Prop :=
  ∃ R : ℝ, ∀ x ∈ S, ∀ y ∈ S, Q.d x y ≤ R

def AgyingiGabaProblem83.Space.Nonexpansive (f : X → X) : Prop :=
  ∀ x y, Q.d (f x) (f y) ≤ Q.d x y

variable {I : Type v} [Preorder I]

def AgyingiGabaProblem83.Space.LeftKCauchy (x : I → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a, ∀ i, a ≤ i → ∀ j, i ≤ j → Q.d (x i) (x j) < ε

def AgyingiGabaProblem83.Space.SymmConverges (x : I → X) (s : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a, ∀ i, a ≤ i → Q.d (x i) s < ε ∧ Q.d s (x i) < ε

/-- The two tail inequalities express equality with the tail limsup, allowing
unbounded initial segments. -/
def AgyingiGabaProblem83.Space.YonedaLimit (x : I → X) (s : X) : Prop :=
  ∀ y ε, 0 < ε →
    (∃ a, ∀ i, a ≤ i → Q.d (x i) y ≤ Q.d s y + ε) ∧
    (∀ a, ∃ i, a ≤ i ∧ Q.d s y ≤ Q.d (x i) y + ε)

def AgyingiGabaProblem83.Space.SeqConvergence : Prop :=
  ∀ x : ℕ → X, Monotone x → Q.Bounded (range x) →
    ∃ s, IsLUB (range x) s ∧ Q.SymmConverges x s

def AgyingiGabaProblem83.Space.BoundedSmyth : Prop :=
  ∀ (I : Type v) [Preorder I] [Nonempty I] [IsDirectedOrder I] (x : I → X),
    Q.Bounded (range x) → Q.LeftKCauchy x → ∃ s, Q.SymmConverges x s

def AgyingiGabaProblem83.Space.DirectedConvergence : Prop :=
  ∀ S : Set X, S.Nonempty → DirectedOn (· ≤ ·) S → Q.Bounded S →
    ∃ s, IsLUB S s ∧ Q.SymmConverges (Subtype.val : S → X) s

def AgyingiGabaProblem83.Space.PreservesDirected : Prop :=
  ∀ f, Q.Nonexpansive f → ∀ S : Set X, S.Nonempty → DirectedOn (· ≤ ·) S →
    ∀ s, IsLUB S s → IsLUB (f '' S) (f s)

def AgyingiGabaProblem83.Space.PreservesSeq : Prop :=
  ∀ f, Q.Nonexpansive f → ∀ x : ℕ → X, Monotone x →
    ∀ s, IsLUB (range x) s → IsLUB (f '' range x) (f s)

def AgyingiGabaProblem83.Space.YonedaContinuous : Prop :=
  ∀ f, Q.Nonexpansive f →
    ∀ (I : Type v) [Preorder I] [Nonempty I] [IsDirectedOrder I] (x : I → X),
      Q.LeftKCauchy x → ∀ s, Q.YonedaLimit x s → Q.YonedaLimit (f ∘ x) (f s)

def AgyingiGabaProblem83.Space.BoundedYonedaContinuous : Prop :=
  ∀ f, Q.Nonexpansive f →
    ∀ (I : Type v) [Preorder I] [Nonempty I] [IsDirectedOrder I] (x : I → X),
      Q.Bounded (range x) → Q.LeftKCauchy x → ∀ s,
        Q.YonedaLimit x s → Q.YonedaLimit (f ∘ x) (f s)

/-- Agyingi–Gaba Problem 8.3, arXiv:2611.32417v2. -/
def wishpool_target_prop : Prop :=
  ∀ {X : Type u} [PartialOrder X] (Q : AgyingiGabaProblem83.Space X),
    (Q.SeqConvergence ↔ Q.BoundedSmyth.{u, v}) ∧
    (Q.SeqConvergence ↔ Q.DirectedConvergence) ∧
    (Q.SeqConvergence ↔ Q.PreservesDirected) ∧
    (Q.SeqConvergence ↔ Q.PreservesSeq) ∧
    (Q.SeqConvergence ↔ Q.BoundedYonedaContinuous.{u, v}) ∧
    (Q.SeqConvergence ↔ Q.YonedaContinuous.{u, v}) ∧
    (Q.SeqConvergence → ∀ f, Q.Nonexpansive f → ∀ a, a ≤ f a →
      Q.Bounded (range fun n : ℕ => f^[n] a) →
      ∃ s, IsLUB (range fun n : ℕ => f^[n] a) s ∧
        Q.SymmConverges (fun n : ℕ => f^[n] a) s ∧ IsLeast {z | a ≤ z ∧ f z = z} s)
