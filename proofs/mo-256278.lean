import OMAStatements.S_mo_256278
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Effective descent for finite projective modules

Source: https://mathoverflow.net/questions/256278
Credit: @tangledlevels

* Faithfulness implies purity. Purity reflects finite projectivity by
  descending the generators and the equations for a splitting. This gives
  `finite_of_effective`, the second conjunct.
* For a pure map, the coaction on a module with descent data recovers it
  from its invariant elements. Purity lets us solve systems of linear
  equations in the original module even when base change is nonflat.
* For strict inclusion, take pairs of residues modulo four of equal parity
  inside the full product. Divisibility by (2,2) fails to descend. Yet every
  finite projective module with descent data has an invariant basis.
* The Transport namespace derives the coaction and its laws from Mathlib's
  descent data and proves the compatibility used to descend morphisms.
-/

namespace OMA.S_mo_256278

open CategoryTheory Opposite TensorProduct

universe u

section Pure
variable {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

private theorem reflect_mem
    (h : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      Function.Injective (TensorProduct.mk R S N 1))
    (K : Submodule R M) (x : M) (hx : 1 ⊗ₜ[R] x ∈ K.baseChange S) :
    x ∈ K := by
  rw [← Submodule.Quotient.mk_eq_zero]
  apply h
  rw [map_zero]
  change K.mkQ.baseChange S (1 ⊗ₜ[R] x) = 0
  obtain ⟨z, hz⟩ := hx
  rw [← hz, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  have he : K.mkQ ∘ₗ K.subtype = 0 := by ext x; exact (Submodule.Quotient.mk_eq_zero K).mpr x.property
  rw [he, LinearMap.baseChange_zero, LinearMap.zero_apply]

set_option maxHeartbeats 600000 in
private theorem reflect_fg
    (h : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      Function.Injective (TensorProduct.mk R S N 1))
    (K : Submodule R M) (hk : (K.baseChange S).FG) : K.FG := by
  classical
  rw [Submodule.baseChange_eq_span, Submodule.fg_span_iff_fg_span_finset_subset] at hk
  obtain ⟨s, hs, he⟩ := hk
  choose x hx hx' using fun i : s => show ∃ x ∈ K, TensorProduct.mk R S M 1 x = i.val
    from hs i.property
  refine Submodule.fg_def.mpr ⟨Set.range x, Set.finite_range _, le_antisymm
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hx)) ?_⟩
  intro y hy
  refine reflect_mem h (Submodule.span R (Set.range x)) y ?_
  have hb := K.tmul_mem_baseChange_of_mem (1 : S) hy
  rw [Submodule.baseChange_eq_span, he] at hb
  refine (Submodule.span_le.mpr ?_ : Submodule.span S (s : Set _) ≤ (Submodule.span R (Set.range x)).baseChange S) hb
  intro z hz
  rw [← show TensorProduct.mk R S M 1 (x ⟨z, hz⟩) = z from hx' ⟨z, hz⟩]
  exact (Submodule.span R (Set.range x)).tmul_mem_baseChange_of_mem (1 : S) (Submodule.subset_span (Set.mem_range_self (⟨z, hz⟩ : s)))

private theorem tensor_lift {n : ℕ} (g : (Fin n → R) →ₗ[R] S ⊗[R] M) :
    ∃ t : S ⊗[R] ((Fin n → R) →ₗ[R] M), ∀ x,
      (LinearMap.applyₗ (R := R) (M₂ := M) x).baseChange S t = g x := by
  let b := Pi.basisFun R (Fin n)
  let e := piRight R S S (fun _ : Fin n => M)
  let z := e.symm (fun i => g (b i))
  refine ⟨(b.constr R (M' := M)).toLinearMap.baseChange S z, ?_⟩
  let ev : (Fin n → R) →ₗ[R] S ⊗[R] M :=
    ((LinearMap.applyₗ (R := S) (M₂ := S ⊗[R] M) ((b.constr R (M' := M)).toLinearMap.baseChange S z)).restrictScalars R) ∘ₗ
      (LinearMap.baseChangeHom R S ((Fin n → R) →ₗ[R] M) M) ∘ₗ LinearMap.applyₗ
  suffices ev = g from fun x => DFunLike.congr_fun this x
  apply b.ext
  intro i
  have he : ∀ w : S ⊗[R] (Fin n → M),
      (LinearMap.applyₗ (R := R) (M₂ := M) (b i)).baseChange S
        ((b.constr R (M' := M)).toLinearMap.baseChange S w) = e w i := by
    intro w
    induction w with
    | zero => simp
    | add a c ha hc => simp only [map_add, Pi.add_apply, ha, hc]
    | tmul s m => simp [e]
  exact (he z).trans (congrFun (e.apply_symm_apply _) i)

private theorem descend_projection
    (h : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      Function.Injective (TensorProduct.mk R S N 1))
    {n : ℕ} (K : Submodule R (Fin n → R)) (hk : K.FG)
    (g : (Fin n → R) →ₗ[R] S ⊗[R] K)
    (hg : ∀ x ∈ K, K.subtype.baseChange S (g x) = 1 ⊗ₜ[R] x) :
    ∃ p : (Fin n → R) →ₗ[R] K, ∀ x ∈ K, K.subtype (p x) = x := by
  obtain ⟨m, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hk
  let L : ((Fin n → R) →ₗ[R] K) →ₗ[R] (Fin m → Fin n → R) :=
    LinearMap.pi fun i => K.subtype ∘ₗ LinearMap.applyₗ (a i)
  obtain ⟨t, ht⟩ := tensor_lift g
  have hm : a ∈ LinearMap.range L := by
    refine reflect_mem h (LinearMap.range L) a ?_
    have he : L.baseChange S t = 1 ⊗ₜ[R] a := by
      apply (piRight R S S (fun _ : Fin m => Fin n → R)).injective
      funext i
      have e : ∀ w, piRight R S S (fun _ : Fin m => Fin n → R) (L.baseChange S w) i =
          K.subtype.baseChange S ((LinearMap.applyₗ (R := R) (M₂ := K) (a i)).baseChange S w) := by
        intro w
        induction w with
        | zero => simp
        | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
        | tmul s f => rfl
      rw [e, ht, hg _ (ha ▸ Submodule.subset_span (Set.mem_range_self i))]
      rfl
    rw [← he]
    exact ⟨L.rangeRestrict.baseChange S t, by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]; rfl⟩
  obtain ⟨p, hp⟩ := hm
  refine ⟨p, ?_⟩
  have he : K ≤ LinearMap.ker (K.subtype ∘ₗ p - LinearMap.id) := by
    conv => lhs; rw [← ha]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i =>
      sub_eq_zero.mpr (congrFun hp i))
  exact fun x hx => sub_eq_zero.mp (he hx)

/-- Purity detects finite projectivity. The kernel of a finite free cover
after scalar extension is the image of the extended kernel. Its generators
and the equations for a projection both descend by purity. -/
theorem finiteProjective_of_pure
    (h : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      Function.Injective (TensorProduct.mk R S N 1))
    [Module.Finite S (S ⊗[R] M)] [Module.Projective S (S ⊗[R] M)] :
    Module.Finite R M ∧ Module.Projective R M := by
  have hfin : Module.Finite R M := ⟨reflect_fg h (⊤ : Submodule R M)
    (by rw [Submodule.baseChange_top]; exact Module.Finite.fg_top)⟩
  refine ⟨hfin, ?_⟩
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let K := LinearMap.ker f
  let F := f.baseChange S
  have hF : Function.Surjective F := LinearMap.lTensor_surjective S hf
  have hex : Function.Exact (K.subtype.baseChange S) F :=
    lTensor_exact S f.exact_subtype_ker_map hf
  have he : LinearMap.ker F = K.baseChange S := hex.linearMap_ker_eq
  have : Module.FinitePresentation S (S ⊗[R] M) := Module.finitePresentation_of_projective _ _
  have hk := reflect_fg h K (he ▸ Module.FinitePresentation.fg_ker F hF)
  obtain ⟨s, hs⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
  let q := LinearMap.id - s ∘ₗ F
  have hq : ∀ x, q x ∈ K.baseChange S := by
    intro x
    rw [← he, LinearMap.mem_ker]
    exact (map_sub F x (s (F x))).trans (sub_eq_zero.mpr (DFunLike.congr_fun hs (F x)).symm)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property
    (K.subtype.baseChange S).rangeRestrict (q.codRestrict (K.baseChange S) hq)
    (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
  obtain ⟨p, hp⟩ := descend_projection h K hk
    (g.restrictScalars R ∘ₗ TensorProduct.mk R S _ 1) (by
      intro x hx
      have eq := congrArg Subtype.val (DFunLike.congr_fun hg (1 ⊗ₜ[R] x))
      refine eq.trans ?_
      change q (1 ⊗ₜ[R] x) = _
      change f x = 0 at hx
      simp [q, F, hx])
  let l := LinearMap.id - K.subtype ∘ₗ p
  have hl : K ≤ LinearMap.ker l := fun x hx => sub_eq_zero.mpr (hp x hx).symm
  let e := f.quotKerEquivOfSurjective hf
  refine Module.Projective.of_split (K.liftQ l hl ∘ₗ e.symm.toLinearMap) f ?_
  ext y
  obtain ⟨x, rfl⟩ := hf y
  change f (K.liftQ l hl (e.symm (e (Submodule.Quotient.mk x)))) = f x
  rw [e.symm_apply_apply, Submodule.liftQ_apply]
  change f (x - (p x).val) = f x
  rw [map_sub, show f (p x).val = 0 from (p x).property, sub_zero]

end Pure

variable {A B : CommRingCat.{u}} {φ : A ⟶ B}

/-- Faithfulness alone forces purity, by testing maps from the free module
of rank one. -/
theorem pure_of_faithful [Functor.Faithful (toModuleDescentData φ)] : IsPure φ := by
  let := φ.hom.toAlgebra
  intro M _ _ x y h
  let f : M → (ModuleCat.of A A ⟶ ModuleCat.of A M) :=
    fun m => ModuleCat.ofHom (LinearMap.toSpanSingleton A M m)
  have he : f x = f y := by
    apply (toModuleDescentData φ).map_injective
    apply Pseudofunctor.DescentData.Hom.ext
    funext i
    change (ModuleCat.extendScalars φ.hom).map (f x) =
      (ModuleCat.extendScalars φ.hom).map (f y)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change B ⊗[A] A at z
    change (LinearMap.toSpanSingleton A M x).baseChange B z =
      (LinearMap.toSpanSingleton A M y).baseChange B z
    induction z with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul b a =>
      change 1 ⊗ₜ[A] x = 1 ⊗ₜ[A] y at h
      have hh := congrArg (fun t : B ⊗[A] M => a • (b • t)) h
      simpa [TensorProduct.tmul_smul, TensorProduct.smul_tmul'] using hh
  simpa [f] using DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) (1 : A)

private def component : ModuleDescentData φ ⥤ ModuleCat B where
  obj D := D.obj ()
  map g := g.hom ()

/-- The second conjunct of the submitted statement. -/
theorem finite_of_effective (h : IsEffectiveDescentForModules φ) :
    IsEffectiveDescentForFiniteProjective φ := by
  let := φ.hom.toAlgebra
  have : (toModuleDescentData φ).IsEquivalence := h
  refine ⟨fun _ _ _ _ => ⟨(toModuleDescentData φ).map_injective, (toModuleDescentData φ).map_surjective⟩, ?_⟩
  intro D hD
  let M := (toModuleDescentData φ).objPreimage D
  let e : (toModuleDescentData φ).obj M ≅ D := (toModuleDescentData φ).objObjPreimageIso D
  let N : ModuleCat B := D.obj ()
  change IsFiniteProjective N at hD
  let i : ModuleCat.of B (B ⊗[A] M) ≅ N := component.mapIso e
  obtain ⟨hf, hp⟩ := hD
  have : Module.Finite B (B ⊗[A] M) := Module.Finite.of_surjective
    i.symm.toLinearEquiv.toLinearMap i.symm.toLinearEquiv.surjective
  have : Module.Projective B (B ⊗[A] M) := Module.Projective.of_equiv i.symm.toLinearEquiv
  exact ⟨M, finiteProjective_of_pure (R := A) (S := B) (M := M)
    (pure_of_faithful (φ := φ)), ⟨e⟩⟩


/-- In particular, effective module descent reflects divisibility. -/
theorem dvd_of_pure (h : IsPure φ) (a x : A) (hd : φ.hom a ∣ φ.hom x) : a ∣ x := by
  let := φ.hom.toAlgebra
  let K := Ideal.span ({a} : Set A)
  rw [← Ideal.mem_span_singleton]
  refine reflect_mem (S := B) h K x ?_
  obtain ⟨b, hb⟩ := hd
  have ha : 1 ⊗ₜ[A] a ∈ K.baseChange B :=
    K.tmul_mem_baseChange_of_mem _ (Ideal.subset_span (Set.mem_singleton a))
  have he (z : A) : (1 : B) ⊗ₜ[A] z = φ.hom z ⊗ₜ[A] (1 : A) := by
    rw [← show z • (1 : B) = φ.hom z by rw [Algebra.smul_def, mul_one]; rfl,
      TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [he, hb, mul_comm, ← smul_eq_mul, ← TensorProduct.smul_tmul', ← he]
  exact (K.baseChange B).smul_mem b ha

namespace Gluing
/- The pullback of two copies of ℤ/4 over ℤ/2. The two residue maps
exhibit the original ring as an equalizer, but (2,0) is divisible by
(2,2) only after passage to the product. -/
abbrev ProductRing := ULift.{u} (ZMod 4 × ZMod 4)
abbrev Residue := ULift.{u} (ZMod 2)

def modTwo : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _

def left : ProductRing.{u} →+* Residue.{u} :=
  ULift.ringEquiv.symm.toRingHom.comp
    (modTwo.comp ((RingHom.fst _ _).comp ULift.ringEquiv.toRingHom))

def right : ProductRing.{u} →+* Residue.{u} :=
  ULift.ringEquiv.symm.toRingHom.comp
    (modTwo.comp ((RingHom.snd _ _).comp ULift.ringEquiv.toRingHom))

abbrev Glue := left.{u}.eqLocus right

abbrev inclusion := CommRingCat.ofHom Glue.{u}.subtype

theorem not_pure : ¬ IsPure inclusion.{u} := by
  intro h
  let x : Glue.{u} := ⟨⟨(2, 0)⟩, congrArg ULift.up (show modTwo 2 = modTwo 0 by decide)⟩
  let a : Glue.{u} := ⟨⟨(2, 2)⟩, rfl⟩
  obtain ⟨b, hb⟩ := dvd_of_pure h a x ⟨⟨(1, 0)⟩, rfl⟩
  have hn : ∀ z : ZMod 4 × ZMod 4, modTwo z.1 = modTwo z.2 →
      (2, 0) ≠ (2, 2) * z := by decide
  exact hn b.val.down (congrArg ULift.down (show left b.val = right b.val from b.property))
    (congrArg (fun t : Glue.{u} => t.val.down) hb)

theorem not_effective : ¬ IsEffectiveDescentForModules inclusion.{u} := by
  intro h
  have : (toModuleDescentData inclusion.{u}).IsEquivalence := h
  exact not_pure (pure_of_faithful (φ := inclusion.{u}))

end Gluing

/-- An injective map of rings already gives faithfulness with projective
target. Any discrepancy is detected by some linear functional. -/
theorem faithful_projective (hi : Function.Injective φ.hom)
    (M N : ModuleCat.{u} A) [Module.Projective A N] :
    Function.Injective (fun f : M ⟶ N => (toModuleDescentData φ).map f) := by
  let := φ.hom.toAlgebra
  intro f g h
  have he : f.hom.baseChange B = g.hom.baseChange B :=
    congrArg (fun t => ((component (φ := φ)).map t).hom) h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  by_contra hn
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero A (sub_ne_zero.mpr hn)
  have e : 1 ⊗ₜ[A] f.hom x = (1 : B) ⊗ₜ[A] g.hom x :=
    DFunLike.congr_fun he (1 ⊗ₜ[A] x)
  have ee := congrArg (fun t => TensorProduct.rid A B (l.baseChange B t)) e
  rw [map_sub, sub_ne_zero] at hl
  apply hl
  apply hi
  simpa only [LinearMap.baseChange_tmul, TensorProduct.rid_tmul, Algebra.smul_def,
    mul_one] using! ee

theorem Gluing.faithful (M N : ModuleCat.{u} Glue.{u}) [Module.Projective Glue N] :
    Function.Injective (fun f : M ⟶ N => (toModuleDescentData inclusion).map f) :=
  faithful_projective (φ := inclusion) Subtype.val_injective M N


/-- Exactness of the first Amitsur equalizer for a pure map. This is
the elementwise descent step for morphisms between canonical data. -/
theorem pure_equalizer (h : IsPure φ) (N : ModuleCat.{u} A) :
    letI := φ.hom.toAlgebra
    let η := TensorProduct.mk A B N 1
    ∀ z : B ⊗[A] N, η.lTensor B z = 1 ⊗ₜ[A] z ↔ ∃! n, η n = z := by
  let := φ.hom.toAlgebra
  intro η z
  constructor
  · intro hz
    have he : z ∈ LinearMap.range η := by
      refine reflect_mem (R := A) (S := B) h (LinearMap.range η) z ?_
      rw [← hz]
      exact ⟨η.rangeRestrict.baseChange B z, by
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]; rfl⟩
    obtain ⟨n, rfl⟩ := he
    exact ⟨n, rfl, fun _ hn => h N hn⟩
  · rintro ⟨n, rfl, _⟩
    rfl

/-- Purity is exactly faithfulness of the comparison functor. -/
theorem pure_iff_faithful : IsPure φ ↔ (toModuleDescentData φ).Faithful := by
  refine ⟨fun h => ⟨?_⟩, fun _ => pure_of_faithful⟩
  let := φ.hom.toAlgebra
  intro M N f g he
  have e : f.hom.baseChange B = g.hom.baseChange B :=
    congrArg (fun t => ((component (φ := φ)).map t).hom) he
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact h N (DFunLike.congr_fun e (1 ⊗ₜ[A] x))

end OMA.S_mo_256278

/-! ## Descent of a module with coaction along a pure map

The difference between the coaction and the unit has the invariants as
kernel. To descend a tensor expression we impose both kernel membership
and the target sum as one linear system. For injectivity we first lift
the relation to a free presentation of the extension ring as a module.
-/

namespace OMA.S_mo_256278
open TensorProduct

universe u

section Coaction
variable {R S N : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup N] [Module R N]

private theorem pure_solve {P : Type u} [AddCommGroup P] [Module R P]
    (h : ∀ (U : Type u) [AddCommGroup U] [Module R U],
      Function.Injective (TensorProduct.mk R S U 1))
    (f : N →ₗ[R] P) (z : S ⊗[R] N) (y : P)
    (he : f.lTensor S z = 1 ⊗ₜ[R] y) : ∃ x, f x = y := by
  let K := LinearMap.range f
  change y ∈ K
  rw [← Submodule.Quotient.mk_eq_zero]
  apply h
  rw [map_zero]
  change K.mkQ.lTensor S (1 ⊗ₜ[R] y) = 0
  have hz : K.mkQ ∘ₗ f = 0 := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero K).mpr ⟨x, rfl⟩
  rw [← he, ← LinearMap.lTensor_comp_apply, hz, LinearMap.lTensor_zero, LinearMap.zero_apply]

variable {M : Type u} [AddCommGroup M] [Module R M]

private theorem pure_specialize
    (h : ∀ (U : Type u) [AddCommGroup U] [Module R U],
      Function.Injective (TensorProduct.mk R S U 1))
    (d : N →ₗ[R] S ⊗[R] N)
    {k : ℕ} (m : Fin k → M) (z : Fin k → S ⊗[R] N)
    (hz : ∀ i, d.lTensor S (z i) = 0)
    (y : M ⊗[R] N)
    (he : ∑ i, m i ⊗ₜ[R] z i = leftComm R S M N (1 ⊗ₜ[R] y)) :
    ∃ x : Fin k → LinearMap.ker d, ∑ i, m i ⊗ₜ[R] (x i).val = y := by
  let f : (Fin k → N) →ₗ[R] (Fin k → S ⊗[R] N) := LinearMap.pi fun i => d ∘ₗ LinearMap.proj i
  let g : (Fin k → N) →ₗ[R] M ⊗[R] N :=
    ∑ i, TensorProduct.mk R M N (m i) ∘ₗ LinearMap.proj i
  let e := piRight R S S (fun _ : Fin k => N)
  let p := prodRight R S S (Fin k → S ⊗[R] N) (M ⊗[R] N)
  let a := piRight R S S (fun _ : Fin k => S ⊗[R] N)
  have hf (w : S ⊗[R] (Fin k → N)) (i : Fin k) :
      a (p ((f.prod g).lTensor S w)).1 i = d.lTensor S (e w i) := by
    induction w with
    | zero => simp
    | tmul s v => rfl
    | add x y hx hy => simp only [map_add, Prod.fst_add, Pi.add_apply, hx, hy]
  have hg (w : S ⊗[R] (Fin k → N)) :
      leftComm R S M N (p ((f.prod g).lTensor S w)).2 = ∑ i, m i ⊗ₜ[R] e w i := by
    induction w with
    | zero => simp
    | tmul s v =>
      change leftComm R S M N (s ⊗ₜ[R] g v) = ∑ i, m i ⊗ₜ[R] (s ⊗ₜ[R] v i)
      simp [g, LinearMap.sum_apply, tmul_sum]
    | add x y hx hy =>
      simp only [map_add, Prod.snd_add, Pi.add_apply, hx, hy, tmul_add, Finset.sum_add_distrib]
  obtain ⟨x, hx⟩ := pure_solve h (f.prod g) (e.symm z) (0, y) (by
    apply p.injective
    apply Prod.ext
    · apply a.injective
      funext i
      rw [hf, LinearEquiv.apply_symm_apply, hz]
      change 0 = a (1 ⊗ₜ[R] (0 : Fin k → S ⊗[R] N)) i
      simp
    · apply (leftComm R S M N).injective
      rw [hg, LinearEquiv.apply_symm_apply, he]
      rfl)
  refine ⟨fun i => ⟨x i, congrFun (congrArg Prod.fst hx) i⟩, ?_⟩
  have hxy : g x = y := congrArg Prod.snd hx
  simpa [g, LinearMap.sum_apply] using hxy

/-- A finite expression for an invariant tensor can be replaced by one
with the same first factors and invariant second factors. -/
private theorem invariant_factors
    (ρ : N →ₗ[R] S ⊗[R] N)
    (h : ∀ (U : Type u) [AddCommGroup U] [Module R U],
      Function.Injective (TensorProduct.mk R S U 1))
    (hc : ∀ x, ρ.lTensor S (ρ x) = (TensorProduct.mk R S N 1).lTensor S (ρ x))
    {k : ℕ} (m : Fin k → M) (n : Fin k → N)
    (y : M ⊗[R] N) (hy : ∑ i, m i ⊗ₜ[R] n i = y)
    (he : ρ.lTensor M y = (TensorProduct.mk R S N 1).lTensor M y) :
    ∃ x : Fin k → LinearMap.ker (ρ - TensorProduct.mk R S N 1),
      ∑ i, m i ⊗ₜ[R] (x i).val = y := by
  refine pure_specialize h (ρ - TensorProduct.mk R S N 1) m (fun i => ρ (n i)) ?_ y ?_
  · intro i
    rw [LinearMap.lTensor_sub, LinearMap.sub_apply, hc, sub_self]
  · rw [← hy] at he ⊢
    simpa only [map_sum, LinearMap.lTensor_tmul, TensorProduct.mk_apply, tmul_sum,
      leftComm_tmul] using he

private theorem invariant_injective {F : Type u} [AddCommGroup F] [Module R F] [Module.Flat R F]
    (f : F →ₗ[R] S) (hf : Function.Surjective f)
    (ρ : N →ₗ[R] S ⊗[R] N)
    (h : ∀ (U : Type u) [AddCommGroup U] [Module R U],
      Function.Injective (TensorProduct.mk R S U 1))
    (hc : ∀ x, ρ.lTensor S (ρ x) = (TensorProduct.mk R S N 1).lTensor S (ρ x)) :
    Function.Injective ((LinearMap.ker (ρ - TensorProduct.mk R S N 1)).subtype.lTensor S) := by
  let K := LinearMap.ker (ρ - TensorProduct.mk R S N 1)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective K hf x
  have hy : f.rTensor N (K.subtype.lTensor F y) = 0 := by
    suffices f.rTensor N (K.subtype.lTensor F y) = K.subtype.lTensor S (f.rTensor K y) from
      this.trans hx
    clear hx
    induction y with
    | zero => simp
    | tmul s k => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hex := rTensor_exact (M := ↥(LinearMap.ker f)) N f.exact_subtype_ker_map hf
  obtain ⟨z, hz⟩ := (hex _).mp hy
  obtain ⟨k, a, b, rfl⟩ := exists_sum_tmul_eq z
  simp only [map_sum, LinearMap.rTensor_tmul, Submodule.coe_subtype] at hz
  have he : ρ.lTensor F (K.subtype.lTensor F y) =
      (TensorProduct.mk R S N 1).lTensor F (K.subtype.lTensor F y) := by
    clear hz hy hx
    induction y with
    | zero => simp
    | tmul s k =>
      have hk : ρ k.val = (TensorProduct.mk R S N 1) k.val := sub_eq_zero.mp k.property
      simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, hk]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨c, hc'⟩ := invariant_factors ρ h hc (fun i => (a i).val) b _ hz he
  have hy' : y = (LinearMap.ker f).subtype.rTensor K (∑ i, a i ⊗ₜ[R] c i) := by
    apply Module.Flat.lTensor_preserves_injective_linearMap K.subtype Subtype.val_injective
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, Submodule.coe_subtype]
    exact hc'.symm
  exact (rTensor_exact (M := ↥(LinearMap.ker f)) K f.exact_subtype_ker_map hf y).mpr ⟨_, hy'.symm⟩

/-- For a pure ring map, extension of scalars from the submodule of
invariants of a counital, coassociative coaction recovers the given module. -/
theorem pure_descent_core [Module S N] [IsScalarTower R S N]
    (ρ : N →ₗ[S] S ⊗[R] N) (ε : S ⊗[R] N →ₗ[S] N)
    (hε : ∀ s x, ε (s ⊗ₜ[R] x) = s • x)
    (h : ∀ (U : Type u) [AddCommGroup U] [Module R U],
      Function.Injective (TensorProduct.mk R S U 1))
    (hc : ∀ x, (ρ.restrictScalars R).lTensor S (ρ x) =
      (TensorProduct.mk R S N 1).lTensor S (ρ x))
    (hu : ∀ x, ε (ρ x) = x) :
    Function.Bijective (ε ∘ₗ
      (LinearMap.ker (ρ.restrictScalars R - TensorProduct.mk R S N 1)).subtype.baseChange S) := by
  let K := LinearMap.ker (ρ.restrictScalars R - TensorProduct.mk R S N 1)
  constructor
  · have he (w : S ⊗[R] K) : ρ (ε (K.subtype.baseChange S w)) = K.subtype.lTensor S w := by
      induction w with
      | zero => simp
      | tmul s k =>
        have hk : ρ k.val = 1 ⊗ₜ[R] k.val := sub_eq_zero.mp k.property
        simp only [LinearMap.baseChange_tmul, Submodule.coe_subtype, hε, map_smul,
          hk, smul_tmul', smul_eq_mul, mul_one, LinearMap.lTensor_tmul]
      | add x y hx hy => simp only [map_add, hx, hy]
    intro x y hxy
    apply invariant_injective (Finsupp.linearCombination R id)
      (Finsupp.linearCombination_surjective R Function.surjective_id) (ρ.restrictScalars R) h hc
    rw [← he, ← he]
    exact congrArg ρ hxy
  · intro x
    obtain ⟨k, a, b, he⟩ := exists_sum_tmul_eq (ρ x)
    obtain ⟨c, hc'⟩ := invariant_factors (ρ.restrictScalars R) h hc a b _ he.symm (hc x)
    refine ⟨∑ i, a i ⊗ₜ[R] c i, ?_⟩
    rw [LinearMap.comp_apply, map_sum]
    simp only [LinearMap.baseChange_tmul, Submodule.coe_subtype]
    rw [hc', hu]

end Coaction
end OMA.S_mo_256278

namespace OMA.S_mo_256278

open CategoryTheory TensorProduct
universe u
section
variable {A B : CommRingCat.{u}}

/-- Extract a coaction from the descent datum. An invariant map that
becomes an isomorphism after extension identifies the datum. -/
def CoactionExists (φ : A ⟶ B) : Prop :=
  letI := φ.hom.toAlgebra
  ∀ D : ModuleDescentData φ,
    let N : ModuleCat.{u} B := D.obj ()
    letI : Module A N := Module.compHom N φ.hom
    letI : IsScalarTower A B N := IsScalarTower.of_compHom A B N
    ∃ (ρ : N →ₗ[B] B ⊗[A] N) (ε : B ⊗[A] N →ₗ[B] N),
      (∀ b x, ε (b ⊗ₜ[A] x) = b • x) ∧
      (∀ x, (ρ.restrictScalars A).lTensor B (ρ x) =
        (TensorProduct.mk A B N 1).lTensor B (ρ x)) ∧
      (∀ x, ε (ρ x) = x) ∧
      ∀ (M : ModuleCat.{u} A) (f : M →ₗ[A] N),
        (∀ m, ρ (f m) = 1 ⊗ₜ[A] f m) → Function.Bijective (ε ∘ₗ f.baseChange B) →
        Nonempty ((toModuleDescentData φ).obj M ≅ D)

/-- Finite projective models of all finite projective coactions. -/
def CoactionModels (φ : A ⟶ B) : Prop :=
  letI := φ.hom.toAlgebra
  ∀ {N : Type u} [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
    [Module.Finite B N] [Module.Projective B N]
    (ρ : N →ₗ[B] B ⊗[A] N) (ε : B ⊗[A] N →ₗ[B] N),
    (∀ b x, ε (b ⊗ₜ[A] x) = b • x) →
    (∀ x, (ρ.restrictScalars A).lTensor B (ρ x) =
      (TensorProduct.mk A B N 1).lTensor B (ρ x)) →
    (∀ x, ε (ρ x) = x) →
    ∃ (M : ModuleCat.{u} A) (_ : Module.Finite A M) (_ : Module.Projective A M) (f : M →ₗ[A] N),
      (∀ m, ρ (f m) = 1 ⊗ₜ[A] f m) ∧ Function.Bijective (ε ∘ₗ f.baseChange B)

theorem ess_of_coaction {φ : A ⟶ B} (he : CoactionExists φ) (hm : CoactionModels φ)
    (D : ModuleDescentData φ) (hD : IsFiniteProjective (R := B) (D.obj ())) :
    ∃ M : ModuleCat.{u} A, IsFiniteProjective M ∧
      Nonempty ((toModuleDescentData φ).obj M ≅ D) := by
  let := φ.hom.toAlgebra
  let N : ModuleCat.{u} B := D.obj ()
  let : Module A N := Module.compHom N φ.hom
  have : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  change IsFiniteProjective N at hD
  obtain ⟨hf, hp⟩ := hD
  obtain ⟨ρ, ε, hε, hc, hu, hi⟩ := he D
  obtain ⟨M, hM, pM, f, hv, hb⟩ := hm (N := N) ρ ε hε hc hu
  exact ⟨M, ⟨hM, pM⟩, hi M f hv hb⟩

theorem coactionModels_of_pure {φ : A ⟶ B} (h : IsPure φ) : CoactionModels φ := by
  let := φ.hom.toAlgebra
  intro N _ _ _ _ _ _ ρ ε hε hc hu
  let K := LinearMap.ker (ρ.restrictScalars A - TensorProduct.mk A B N 1)
  have hb := pure_descent_core ρ ε hε h hc hu
  let e : (B ⊗[A] K) ≃ₗ[B] N := LinearEquiv.ofBijective (ε ∘ₗ K.subtype.baseChange B) hb
  have : Module.Finite B (B ⊗[A] K) := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have : Module.Projective B (B ⊗[A] K) := Module.Projective.of_equiv e.symm
  obtain ⟨hf, hp⟩ := finiteProjective_of_pure (R := A) (S := B) (M := K) h
  exact ⟨ModuleCat.of A K, hf, hp, K.subtype, fun x => sub_eq_zero.mp x.property, hb⟩

end
end OMA.S_mo_256278

namespace OMA.S_mo_256278

open CategoryTheory Opposite TensorProduct

universe u

variable {A B : CommRingCat.{u}} {φ : A ⟶ B}

/-- An arrow between canonical descent data takes generators into the
equalizer of the two maps into the double tensor product. -/
def CanonicalCompatible (φ : A ⟶ B) : Prop :=
  letI := φ.hom.toAlgebra
  ∀ (M N : ModuleCat.{u} A)
    (g : (toModuleDescentData φ).obj M ⟶ (toModuleDescentData φ).obj N) (x : M),
    let f : B ⊗[A] M →ₗ[B] B ⊗[A] N :=
      (show ModuleCat.of B (B ⊗[A] M) ⟶ ModuleCat.of B (B ⊗[A] N) from g.hom ()).hom
    (TensorProduct.mk A B N 1).lTensor B (f (1 ⊗ₜ[A] x)) = 1 ⊗ₜ[A] f (1 ⊗ₜ[A] x)

private theorem full_of_equalizer (hc : CanonicalCompatible φ) (M N : ModuleCat.{u} A)
    (hi : letI := φ.hom.toAlgebra
          Function.Injective (TensorProduct.mk A B N 1))
    (he : letI := φ.hom.toAlgebra
          let η := TensorProduct.mk A B N 1
          ∀ z : B ⊗[A] N, η.lTensor B z = 1 ⊗ₜ[A] z → ∃ n, η n = z) :
    Function.Surjective (fun f : M ⟶ N => (toModuleDescentData φ).map f) := by
  let := φ.hom.toAlgebra
  let η := TensorProduct.mk A B N 1
  intro g
  let f : B ⊗[A] M →ₗ[B] B ⊗[A] N :=
    (show ModuleCat.of B (B ⊗[A] M) ⟶ ModuleCat.of B (B ⊗[A] N) from g.hom ()).hom
  let t := f.restrictScalars A ∘ₗ TensorProduct.mk A B M 1
  choose p hp using fun x => show ∃ n, η n = t x from he _ (hc M N g x)
  let l : M →ₗ[A] N := {
    toFun := p
    map_add' x y := hi (by change η _ = η _; rw [hp, map_add, map_add, hp, hp])
    map_smul' a x := hi (by change η _ = η (a • p x); rw [hp, map_smul, map_smul, hp]) }
  refine ⟨ModuleCat.ofHom l, Pseudofunctor.DescentData.Hom.ext ?_⟩
  funext i
  cases i
  apply ModuleCat.hom_ext
  change l.baseChange B = f
  apply LinearMap.ext
  intro z
  induction z with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul b x =>
    have hx : l.baseChange B (1 ⊗ₜ[A] x) = f (1 ⊗ₜ[A] x) := hp x
    have hb : b ⊗ₜ[A] x = b • ((1 : B) ⊗ₜ[A] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hb, map_smul, map_smul, hx]

theorem pure_map_bijective (h : IsPure φ) (hc : CanonicalCompatible φ)
    (M N : ModuleCat.{u} A) :
    Function.Bijective (fun f : M ⟶ N => (toModuleDescentData φ).map f) := by
  have : (toModuleDescentData φ).Faithful := pure_iff_faithful.mp h
  exact ⟨(toModuleDescentData φ).map_injective,
    full_of_equalizer hc M N (h N) fun z hz => ((pure_equalizer h N z).mp hz).exists⟩

namespace Gluing
section Equalizer
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
  (left right : S →+* T) (agree : ∀ a : R, left (algebraMap R S a) = right (algebraMap R S a))

include agree

private theorem scalar_test {N : Type u} [AddCommGroup N] [Module R N]
    (c : S ⊗[R] N →ₗ[S] S) (hc : ∀ x : N, left (c (1 ⊗ₜ[R] x)) = right (c (1 ⊗ₜ[R] x)))
    (z : S ⊗[R] N) (hz : (TensorProduct.mk R S N 1).lTensor S z = 1 ⊗ₜ[R] z) :
    left (c z) = right (c z) := by
  let d : S →+ S →+ T := {
    toFun s := {
      toFun t := left s * right t
      map_zero' := by simp
      map_add' := by simp [mul_add] }
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_mul] }
  have hd : ∀ (a : R) (s t : S), d (a • s) t = d s (a • t) := by
    intro a s t
    change left (a • s) * right t = left s * right (a • t)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, agree]
    ac_rfl
  let w := TensorProduct.liftAddHom d hd
  have h : ∀ x : S ⊗[R] N, w ((c.restrictScalars R).lTensor S
      ((TensorProduct.mk R S N 1).lTensor S x)) = left (c x) := by
    intro x
    induction x with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul s y =>
      change left s * right (c (1 ⊗ₜ[R] y)) = _
      rw [← hc, ← map_mul, ← smul_eq_mul, ← map_smul]
      change left (c ((s * 1) ⊗ₜ[R] y)) = _
      rw [mul_one]
  rw [← h, hz]
  change left 1 * right (c z) = _
  rw [map_one, one_mul]

/-- The two residue maps detect the image on each coordinate of a finite free
module. Splitting a finite free cover gives the result for finite projectives. -/
private theorem projective_equalizer (hi : Function.Injective (algebraMap R S))
    (hr : ∀ s, left s = right s → ∃ r, algebraMap R S r = s)
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N] :
    let η := TensorProduct.mk R S N 1
    Function.Injective η ∧ ∀ z : S ⊗[R] N,
      η.lTensor S z = 1 ⊗ₜ[R] z → ∃ n, η n = z := by
  intro η
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R N
  obtain ⟨j, hj⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let e := piScalarRight R S S (Fin n)
  let c := e.toLinearMap ∘ₗ j.baseChange S
  have hj' : Function.Injective j := Function.LeftInverse.injective
    (show Function.LeftInverse p j from fun x => DFunLike.congr_fun hj x)
  have ce : ∀ (x : N) (i : Fin n), c (η x) i = algebraMap R S (j x i) := by
    intro x i
    change (j x i) • (1 : S) = _
    rw [Algebra.smul_def, mul_one]
  constructor
  · intro x y h
    apply hj'
    funext i
    apply hi
    rw [← ce, ← ce, h]
  · intro z hz
    have hm (i : Fin n) : ∃ r, algebraMap R S r = c z i := by
      refine hr _ (scalar_test left right agree (LinearMap.proj i ∘ₗ c) ?_ z hz)
      intro x
      change left (c (η x) i) = right (c (η x) i)
      rw [ce]
      exact agree _
    choose y hy using hm
    have he : j.baseChange S z = 1 ⊗ₜ[R] y := by
      apply e.injective
      funext i
      change c z i = y i • (1 : S)
      rw [Algebra.smul_def, mul_one, hy]
    refine ⟨p y, ?_⟩
    change p.baseChange S ((1 : S) ⊗ₜ[R] y) = z
    rw [← he, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hj, LinearMap.baseChange_id,
      LinearMap.id_apply]

end Equalizer

theorem map_bijective (hc : CanonicalCompatible inclusion.{u})
    (M N : ModuleCat.{u} Glue.{u}) (hN : IsFiniteProjective (R := CommRingCat.of Glue.{u}) N) :
    Function.Bijective (fun f : M ⟶ N => (toModuleDescentData inclusion).map f) := by
  let : Algebra Glue.{u} ProductRing.{u} := inclusion.hom.toAlgebra
  obtain ⟨hfin, hproj⟩ := hN
  obtain ⟨hi, he⟩ := projective_equalizer (R := Glue.{u}) left.{u} right (fun x => x.property)
    Subtype.val_injective (fun s hs => ⟨⟨s, hs⟩, rfl⟩) N
  exact ⟨faithful M N, full_of_equalizer hc M N hi he⟩

end Gluing

end OMA.S_mo_256278

namespace OMA.S_mo_256278

open CategoryTheory TensorProduct
universe u

/-- An invariant basis provides the desired finite free descent. -/
theorem free_transfer {A B N : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
    (ρ : N →ₗ[B] B ⊗[A] N) (ε : B ⊗[A] N →ₗ[B] N)
    (hε : ∀ b x, ε (b ⊗ₜ[A] x) = b • x)
    {ι : Type u} [Fintype ι] (v : ι → N) (hv : ∀ i, ρ (v i) = 1 ⊗ₜ[A] v i)
    (hb : Function.Bijective (Fintype.linearCombination B v)) :
    ∃ (M : ModuleCat.{u} A) (_ : Module.Finite A M) (_ : Module.Projective A M) (f : M →ₗ[A] N),
      (∀ m, ρ (f m) = 1 ⊗ₜ[A] f m) ∧ Function.Bijective (ε ∘ₗ f.baseChange B) := by
  classical
  let f := Fintype.linearCombination A v
  have hinv (m : ι → A) : ρ (f m) = 1 ⊗ₜ[A] f m := by
    change ρ.restrictScalars A (f m) = TensorProduct.mk A B N 1 (f m)
    simp only [f, Fintype.linearCombination_apply, map_sum, map_smul,
      LinearMap.restrictScalars_apply, hv, TensorProduct.mk_apply]
  refine ⟨ModuleCat.of A (ι → A), inferInstanceAs (Module.Finite A (ι → A)),
    inferInstanceAs (Module.Projective A (ι → A)), f, hinv, ?_⟩
  let e := piScalarRight A B B ι
  have he : ε ∘ₗ f.baseChange B = Fintype.linearCombination B v ∘ₗ e.toLinearMap := by
    apply LinearMap.ext
    intro z
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      change ε (b ⊗ₜ[A] f m) = Fintype.linearCombination B v (e (b ⊗ₜ[A] m))
      rw [hε]
      simp only [e, f, Fintype.linearCombination_apply, piScalarRight_apply,
        piScalarRightHom_tmul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_assoc, smul_comm]
  change Function.Bijective (ε ∘ₗ f.baseChange B)
  rw [he]
  exact hb.comp e.bijective

end OMA.S_mo_256278

/-! ## An invariant basis for the equal-parity example

The coordinate idempotents reduce the coaction to two terms. Transferring
a relation to each coordinate modulo two shows that a minimal invariant
generating family has only even relations. Its relation module is a direct
summand by projectivity. It vanishes because the ideal (2) has square zero.
-/

namespace OMA.S_mo_256278.Gluing
open TensorProduct
universe u
noncomputable section
local instance : Algebra Glue.{u} ProductRing.{u} := inclusion.hom.toAlgebra
variable {N : Type u} [AddCommGroup N] [Module ProductRing.{u} N] [Module Glue.{u} N] [IsScalarTower Glue.{u} ProductRing.{u} N]

/- The two coordinate idempotents split tensors into two terms. The maps
`d i` repeat one coordinate in both factors. They are linear over the
pullback modulo 2, so they induce maps from tensors to the quotient by 2. -/
private def e : ProductRing.{u} := ⟨(1,0)⟩
private def f : ProductRing.{u} := ⟨(0,1)⟩
private def d (i : Bool) (b : ProductRing.{u}) : ProductRing.{u} :=
  if i then ⟨(b.down.1,b.down.1)⟩ else ⟨(b.down.2,b.down.2)⟩

private lemma d_smul (i : Bool) (a : Glue.{u}) (b : ProductRing.{u}) :
    ∃ c : ProductRing.{u}, d i (a • b) - a • d i b = 2 * c := by
  have hd : ∀ (z w : ZMod 4 × ZMod 4), modTwo z.1 = modTwo z.2 →
      ∃ c : ZMod 4 × ZMod 4,
      (d.{0} i ⟨z * w⟩).down - z * (d.{0} i ⟨w⟩).down = 2 * c := by
    cases i <;> decide
  obtain ⟨c, hc⟩ := hd a.val.down b.down
    (congrArg ULift.down (show left a.val = right a.val from a.property))
  refine ⟨⟨c⟩, ?_⟩
  cases i <;> exact congrArg ULift.up hc

private def twice : Submodule Glue.{u} N :=
  LinearMap.range ((2 : ℕ) • (LinearMap.id : N →ₗ[Glue.{u}] N) : N →ₗ[Glue.{u}] N)

private def transfer (i : Bool) : ProductRing.{u} ⊗[Glue.{u}] N →ₗ[Glue.{u}] N ⧸ (twice (N := N)) :=
  TensorProduct.lift
    { toFun := fun b => twice.mkQ ∘ₗ ((LinearMap.lsmul ProductRing.{u} N (d i b)).restrictScalars Glue.{u})
      map_add' := by
        intro b c
        apply LinearMap.ext
        intro x
        have h : d i (b + c) = d i b + d i c := by cases i <;> rfl
        change twice.mkQ (d i (b + c) • x) = twice.mkQ (d i b • x) + twice.mkQ (d i c • x)
        rw [h, add_smul, map_add]
      map_smul' := by
        intro a b
        apply LinearMap.ext
        intro x
        change twice.mkQ (d i (a • b) • x) = a • twice.mkQ (d i b • x)
        rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
          ← smul_assoc, ← sub_smul]
        obtain ⟨c,hc⟩ := d_smul i a b
        rw [hc, mul_smul]
        exact ⟨c • x, by change (2 : ℕ) • (c • x) = _; rw [two_nsmul,two_smul]⟩ }

private lemma transfer_tmul (i : Bool) (b : ProductRing.{u}) (x : N) :
    transfer i (b ⊗ₜ[Glue.{u}] x) = twice.mkQ (d i b • x) := rfl

private lemma transfer_first (x y : N) :
    transfer true (e ⊗ₜ[Glue.{u}] x + f ⊗ₜ[Glue.{u}] y) = twice.mkQ x := by
  rw [map_add, transfer_tmul, transfer_tmul, show d true e.{u} = 1 from rfl,
    show d true f.{u} = 0 from rfl, one_smul, zero_smul, map_zero, add_zero]

private lemma transfer_second (x y : N) :
    transfer false (e ⊗ₜ[Glue.{u}] x + f ⊗ₜ[Glue.{u}] y) = twice.mkQ y := by
  rw [map_add, transfer_tmul, transfer_tmul, show d false e.{u} = 0 from rfl,
    show d false f.{u} = 1 from rfl, one_smul, zero_smul, map_zero, zero_add]

omit [Module ProductRing.{u} N] [IsScalarTower Glue.{u} ProductRing.{u} N] in
private lemma split_tensor (z : ProductRing.{u} ⊗[Glue.{u}] N) :
    ∃ x y : N, z = e ⊗ₜ[Glue.{u}] x + f ⊗ₜ[Glue.{u}] y := by
  induction z with
  | zero => exact ⟨0,0,by simp⟩
  | add z w hz hw =>
    obtain ⟨x,y,rfl⟩ := hz
    obtain ⟨u,v,rfl⟩ := hw
    exact ⟨x+u,y+v,by rw [tmul_add,tmul_add]; abel⟩
  | tmul b x =>
    let a : Glue.{u} := ⟨d true b, rfl⟩
    let c : Glue.{u} := ⟨d false b, rfl⟩
    refine ⟨a • x,c • x, ?_⟩
    rw [← smul_tmul, ← smul_tmul, ← add_tmul]
    have hb : b = a • e + c • f := by
      apply ULift.ext
      change b.down = (b.down.1,b.down.1) * (1,0) + (b.down.2,b.down.2) * (0,1)
      ext <;> simp
    exact congrArg (fun t => t ⊗ₜ[Glue.{u}] x) hb

variable (ρ : N →ₗ[ProductRing.{u}] ProductRing.{u} ⊗[Glue.{u}] N) (ε : ProductRing.{u} ⊗[Glue.{u}] N →ₗ[ProductRing.{u}] N)
  (hε : ∀ b x, ε (b ⊗ₜ[Glue.{u}] x) = b • x)
  (hu : ∀ x, ε (ρ x) = x)
  (hc : ∀ x, (ρ.restrictScalars Glue.{u}).lTensor ProductRing.{u} (ρ x) =
    (TensorProduct.mk Glue.{u} ProductRing.{u} N 1).lTensor ProductRing.{u} (ρ x))

include hε in
private lemma twice_tensor (z : ProductRing.{u} ⊗[Glue.{u}] N) :
    (2 : ℕ) • z = 1 ⊗ₜ[Glue.{u}] ((2 : ℕ) • ε z) := by
  induction z with
  | zero => simp
  | add a b ha hb => rw [smul_add, map_add, smul_add, tmul_add, ha, hb]
  | tmul b x =>
    have he : (2 : ℕ) • b ∈ Glue.{u} := by
      have he' : ∀ a : ZMod 4 × ZMod 4, modTwo ((2 : ℕ) • a).1 = modTwo ((2 : ℕ) • a).2 := by decide
      exact congrArg ULift.up (he' b.down)
    let a : Glue.{u} := ⟨(2 : ℕ) • b, he⟩
    rw [smul_tmul', hε, ← smul_assoc, ← show algebraMap Glue.{u} ProductRing.{u} a = (2 : ℕ) • b from rfl,
      show algebraMap Glue.{u} ProductRing.{u} a • x = a • x from
        @IsScalarTower.algebraMap_smul Glue.{u} ProductRing.{u} N _ _ _ _ _ ‹IsScalarTower Glue.{u} ProductRing.{u} N› a x,
      ← smul_tmul]
    have ht : a • (1 : ProductRing.{u}) = algebraMap Glue.{u} ProductRing.{u} a := by
      change algebraMap Glue.{u} ProductRing.{u} a * 1 = _
      exact mul_one _
    rw [ht]

include hε hu in
private lemma invariant_of_even (x : N)
    (h : ρ x - 1 ⊗ₜ[Glue.{u}] x ∈ twice) : ρ x = 1 ⊗ₜ[Glue.{u}] x := by
  apply sub_eq_zero.mp
  obtain ⟨z,hz⟩ := h
  change (2 : ℕ) • z = _ at hz
  have he := congrArg ε hz
  rw [map_nsmul, map_sub, hu, hε, one_smul, sub_self] at he
  rw [← hz, twice_tensor ε hε, he, tmul_zero]

/- Each term of the coaction gives an invariant generator. Coassociativity
first gives invariance modulo 2, then the counit removes the error since
every double in the product belongs to the pullback. -/
include hε hu hc in
private lemma invariant_span : Submodule.span ProductRing.{u} {x | ρ x = 1 ⊗ₜ[Glue.{u}] x} = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨x,y,ht⟩ := split_tensor (ρ t)
  have h := hc t
  simp only [ht, map_add, LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars,
    TensorProduct.mk_apply] at h
  have hx : ρ x = 1 ⊗ₜ[Glue.{u}] x := by
    apply invariant_of_even ρ ε hε hu
    have q := congrArg (transfer true) h
    rw [transfer_first, transfer_first, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq] at q
    exact q
  have hy : ρ y = 1 ⊗ₜ[Glue.{u}] y := by
    apply invariant_of_even ρ ε hε hu
    have q := congrArg (transfer false) h
    rw [transfer_second, transfer_second, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq] at q
    exact q
  rw [← hu t, ht, map_add, hε, hε]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hx))
    (Submodule.smul_mem _ _ (Submodule.subset_span hy))

omit [Module Glue.{u} N] [IsScalarTower Glue.{u} ProductRing.{u} N] in
private lemma nakayama_two (K : Submodule ProductRing.{u} N)
    (hs : K ⊔ LinearMap.range (LinearMap.lsmul ProductRing.{u} N 2) = ⊤) : K = ⊤ := by
  have hc : ∀ x : N, ∃ y ∈ K, ∃ z : N, y + (2 : ProductRing.{u}) • z = x := by
    intro x
    obtain ⟨y,hy,_,⟨z,rfl⟩,he⟩ := Submodule.mem_sup.mp
      (hs.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ProductRing.{u} N)) :
        x ∈ K ⊔ LinearMap.range (LinearMap.lsmul ProductRing.{u} N 2))
    exact ⟨y,hy,z,he⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,z,rfl⟩ := hc x
  obtain ⟨u,hu,v,rfl⟩ := hc z
  rw [smul_add, smul_smul, show (2 : ProductRing.{u}) * 2 = 0 from rfl, zero_smul, add_zero]
  exact K.add_mem hy (K.smul_mem _ hu)

private lemma transfer_relation {ι : Type u} [Fintype ι] (v : ι → N)
    (hv : ∀ j, ρ (v j) = 1 ⊗ₜ[Glue.{u}] v j)
    (g : ι → ProductRing.{u}) (hg : Fintype.linearCombination ProductRing.{u} v g = 0) (i : Bool) :
    ∑ j, d i (g j) • v j ∈ LinearMap.range (LinearMap.lsmul ProductRing.{u} N 2) := by
  have h := congrArg ρ hg
  simp only [Fintype.linearCombination_apply, map_sum, map_smul, hv,
    show ∀ b : ProductRing.{u}, ∀ x : N, b • (1 ⊗ₜ[Glue.{u}] x) = b ⊗ₜ[Glue.{u}] x from
      fun b x => by change (b * 1) ⊗ₜ[Glue.{u}] x = _; rw [mul_one], map_zero] at h
  have ht := congrArg (transfer i) h
  simp only [map_sum, map_zero, transfer_tmul] at ht
  rw [← map_sum] at ht
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero twice).mp ht
  refine ⟨x, ?_⟩
  change (2 : ℕ) • x = _ at hx
  change (2 : ProductRing.{u}) • x = _
  rwa [two_smul, ← two_nsmul]
/- Glue.{u} relation with an odd coordinate would transfer to one with a unit
coefficient modulo 2. Nakayama would then allow deleting a generator. -/
private lemma relation_even (s : Finset N)
    (hs : Minimal (fun t : Finset N => (t : Set N) ⊆ {x | ρ x = 1 ⊗ₜ[Glue.{u}] x} ∧
      Submodule.span ProductRing.{u} (t : Set N) = ⊤) s)
    (g : s → ProductRing.{u}) (hg : Fintype.linearCombination ProductRing.{u} (fun j : s => j.val) g = 0) (k : s) :
    ∃ c : ProductRing.{u}, g k = 2 * c := by
  classical
  have hne (i : Bool) : d i (g k) * d i (g k) ≠ 1 := by
    intro he
    let K := Submodule.span ProductRing.{u} (s.erase k.val : Set N)
    let L := K ⊔ LinearMap.range (LinearMap.lsmul ProductRing.{u} N 2)
    have hmem (j : s) (hj : j ≠ k) : j.val ∈ L :=
      (show K ≤ L from le_sup_left) (Submodule.subset_span
        (Finset.mem_erase.mpr ⟨fun h => hj (Subtype.ext h), j.property⟩))
    have hk : k.val ∈ L := by
      have ht : ∑ j : s, d i (g j) • j.val ∈ L :=
        (show LinearMap.range (LinearMap.lsmul ProductRing.{u} N 2) ≤ L from le_sup_right)
          (transfer_relation ρ (fun j : s => j.val) (fun j => hs.1.1 j.property) g hg i)
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at ht
      have hm : ∑ j ∈ Finset.univ.erase k, d i (g j) • j.val ∈ L :=
        L.sum_mem fun j hj => L.smul_mem _ (hmem j (Finset.mem_erase.mp hj).1)
      have h := L.smul_mem (d i (g k)) ((L.add_mem_iff_right hm).mp ht)
      rwa [smul_smul, he, one_smul] at h
    have hl : L = ⊤ := by
      apply top_unique
      rw [← hs.1.2]
      apply Submodule.span_le.mpr
      intro x hx
      have hm : (⟨x,hx⟩ : s).val ∈ L := by
        by_cases h : (⟨x,hx⟩ : s) = k
        · rw [h]; exact hk
        exact hmem _ h
      exact hm
    exact (Finset.erase_ssubset k.property).2 (hs.2
      ⟨fun _ hx => hs.1.1 (Finset.mem_of_mem_erase hx), nakayama_two K hl⟩
      (Finset.erase_subset k.val s))
  have h : ∀ a : ZMod 4 × ZMod 4, a.1 * a.1 ≠ 1 → a.2 * a.2 ≠ 1 →
      ∃ c, a = 2 * c := by decide
  obtain ⟨c,hc⟩ := h (g k).down (fun p => hne true (congrArg ULift.up (Prod.ext p p)))
    (fun p => hne false (congrArg ULift.up (Prod.ext p p)))
  exact ⟨⟨c⟩, congrArg ULift.up hc⟩

/- A split kernel contained in twice the free module is zero since 4 = 0. -/
omit [Module Glue.{u} N] [IsScalarTower Glue.{u} ProductRing.{u} N] in
private lemma kernel_trivial {ι : Type u} [Module.Projective ProductRing.{u} N] (F : (ι → ProductRing.{u}) →ₗ[ProductRing.{u}] N)
    (hF : Function.Surjective F) (hK : ∀ x, F x = 0 → ∀ j, ∃ c : ProductRing.{u}, x j = 2*c) :
    Function.Injective F := by
  obtain ⟨g,hg⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  choose y hy using hK x hx
  have he : x = (2 : ProductRing.{u}) • y := funext hy
  let z := y - g (F y)
  have hz : F z = 0 := by
    dsimp [z]
    rw [map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hg (F y)).symm
  choose w hw using hK z hz
  have hw' : z = (2 : ProductRing.{u}) • w := funext hw
  have h2 : (2 : ProductRing.{u}) • z = x := by
    dsimp [z]
    rw [two_smul _ y] at he
    rw [two_smul, sub_add_sub_comm, ← map_add, ← map_add, ← he, hx, map_zero, sub_zero]
  rw [← h2, hw', smul_smul, show (2 : ProductRing.{u}) * 2 = 0 from rfl, zero_smul]

include hε hu hc in
/-- The equal-parity inclusion admits finite free descent for every finite
projective module with a coaction. -/
theorem free_of_coaction [Module.Finite ProductRing.{u} N] [Module.Projective ProductRing.{u} N] :
    ∃ (M : ModuleCat.{u} Glue.{u}) (_ : Module.Finite Glue.{u} M) (_ : Module.Projective Glue.{u} M)
      (g : M →ₗ[Glue.{u}] N), (∀ m, ρ (g m) = 1 ⊗ₜ[Glue.{u}] g m) ∧ Function.Bijective (ε ∘ₗ g.baseChange ProductRing.{u}) := by
  classical
  let P (s : Finset N) := (s : Set N) ⊆ {x | ρ x = 1 ⊗ₜ[Glue.{u}] x} ∧
      Submodule.span ProductRing.{u} (s : Set N) = ⊤
  have ht := invariant_span ρ ε hε hu hc
  obtain ⟨s, hs⟩ : ∃ s, Minimal P s := by
    apply exists_minimal_of_wellFoundedLT
    obtain ⟨s, hsub, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
      {x | ρ x = 1 ⊗ₜ[Glue.{u}] x}).mp (ht.symm ▸ Module.Finite.fg_top)
    exact ⟨s, hsub, he.symm.trans ht⟩
  let v : s → N := fun j => j.val
  have hr : Set.range v = (s : Set N) := by
    ext x
    exact ⟨by rintro ⟨j,rfl⟩; exact j.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have hF : Function.Surjective (Fintype.linearCombination ProductRing.{u} v) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hr]
    exact hs.1.2
  exact @free_transfer Glue.{u} ProductRing.{u} N _ _ _ _ _ _
    ‹IsScalarTower Glue.{u} ProductRing.{u} N› ρ ε hε _ _ v (fun j => hs.1.1 j.property)
    ⟨kernel_trivial _ hF (relation_even ρ s hs), hF⟩

end
end OMA.S_mo_256278.Gluing

namespace OMA.S_mo_256278
/-! ## Transitions and base change

Write `T f M` for extension along a ring map and `U f` for its unit.
The transition `tr D p q` goes from the pullback along `p` to that along
`q`. We use the cocycle and naturality axioms directly, evaluating maps
on generators to handle the pseudofunctor's composition isomorphisms.
-/
namespace Transport
open CategoryTheory Opposite TensorProduct ModuleCat
open scoped ChangeOfRings
universe u
noncomputable section

variable {A B C E : CommRingCat.{u}}

abbrev T (f : A ⟶ B) (M : ModuleCat.{u} A) := (extendScalars f.hom).obj M

def U (f : A ⟶ B) {M : ModuleCat.{u} A} : M →+ T f M :=
  letI := f.hom.toAlgebra
  (TensorProduct.mk A B M 1).toAddMonoidHom

lemma U_smul (f : A ⟶ B) {M : ModuleCat.{u} A} (a : A) (x : M) :
    U f (a • x) = f.hom a • U f x := by
  let := f.hom.toAlgebra
  change (1 : B) ⊗ₜ[A] (a • x) = (f.hom a * 1) ⊗ₜ[A] x
  rw [← TensorProduct.smul_tmul, Algebra.smul_def]
  rfl

def cmp (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C) (h : f ≫ g = k)
    (M : ModuleCat.{u} A) : T k M ⟶ T g (T f M) :=
  (modulePseudofunctor.mapComp' f.op.op.toLoc g.op.op.toLoc k.op.op.toLoc
    (by subst k; rfl)).hom.toNatTrans.app M

def back (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C) (h : f ≫ g = k)
    (M : ModuleCat.{u} A) : T g (T f M) ⟶ T k M :=
  (modulePseudofunctor.mapComp' f.op.op.toLoc g.op.op.toLoc k.op.op.toLoc
    (by subst k; rfl)).inv.toNatTrans.app M

lemma cmp_U (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C) (h : f ≫ g = k)
    {M : ModuleCat.{u} A} (x : M) : cmp f g k h M (U k x) = U g (U f x) := by
  subst k
  exact extendScalarsComp_hom_app_one_tmul f.hom g.hom M x

lemma back_U (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C) (h : f ≫ g = k)
    {M : ModuleCat.{u} A} (x : M) : back f g k h M (U g (U f x)) = U k x := by
  rw [← cmp_U f g k h]
  subst k
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((extendScalarsComp f.hom g.hom).hom_inv_id_app M)) (U (f ≫ g) x)

variable {φ : A ⟶ B} (D : ModuleDescentData φ)
abbrev V : ModuleCat.{u} B := D.obj ()

def tr (p q : B ⟶ C) (h : φ ≫ p = φ ≫ q) : T p (V D) ⟶ T q (V D) :=
  D.hom (φ ≫ p).op (i₁ := ()) (i₂ := ()) p.op q.op rfl (by rw [h]; rfl)

lemma tr_self (p : B ⟶ C) : tr D p p rfl = 𝟙 _ :=
  D.hom_self (φ ≫ p).op (i := ()) p.op rfl

lemma tr_comp (p q r : B ⟶ C) (h : φ ≫ p = φ ≫ q) (k : φ ≫ q = φ ≫ r) :
    tr D p q h ≫ tr D q r k = tr D p r (h.trans k) := by
  have eq : tr D q r k =
      D.hom (φ ≫ p).op (i₁ := ()) (i₂ := ()) q.op r.op (by rw [h]; rfl)
        (by rw [h, k]; rfl) := by
    unfold tr
    congr 1; rw [h]
  rw [eq]
  exact D.hom_comp (φ ≫ p).op (i₁ := ()) (i₂ := ()) (i₃ := ()) p.op q.op r.op rfl
    (by rw [h]; rfl) (by rw [h, k]; rfl)

def push (p : B ⟶ C) (g : C ⟶ E) (r : B ⟶ E) (h : p ≫ g = r)
    (N : ModuleCat.{u} B) : T p N →+ T r N :=
  (back p g r h N).hom.toAddMonoidHom.comp (U g)

lemma push_U (p : B ⟶ C) (g : C ⟶ E) (r : B ⟶ E) (h : p ≫ g = r)
    {N : ModuleCat.{u} B} (x : N) : push p g r h N (U p x) = U r x :=
  back_U p g r h x

lemma push_smul (p : B ⟶ C) (g : C ⟶ E) (r : B ⟶ E) (h : p ≫ g = r)
    (N : ModuleCat.{u} B) (c : C) (y : T p N) :
    push p g r h N (c • y) = g.hom c • push p g r h N y := by
  change (back p g r h N).hom (U g (c • y)) = _
  rw [U_smul, map_smul]
  rfl

lemma tr_pull (p q : B ⟶ C) (h : φ ≫ p = φ ≫ q) (g : C ⟶ E) (r s : B ⟶ E)
    (k : φ ≫ r = φ ≫ s) (hr : p ≫ g = r) (hs : q ≫ g = s) (x : V D) :
    push q g s hs (V D) (tr D p q h (U p x)) = tr D r s k (U r x) := by
  have he : cmp p g r hr (V D) ≫ (extendScalars g.hom).map (tr D p q h) ≫
      back q g s hs (V D) = tr D r s k :=
    D.pullHom_hom g.op (φ ≫ p).op (φ ≫ r).op (by rw [← hr, ← Category.assoc]; rfl)
      (i₁ := ()) (i₂ := ()) p.op q.op rfl (by rw [h]; rfl) r.op s.op
      (by rw [← hr]; rfl) (by rw [← hs]; rfl)
  rw [← he, ModuleCat.comp_apply, cmp_U]
  rfl

lemma tr_canonical (M : ModuleCat.{u} A) (p q : B ⟶ C) (h : φ ≫ p = φ ≫ q)
    (x : M) :
    tr ((toModuleDescentData φ).obj M) p q h (U p (U φ x)) = U q (U φ x) := by
  change cmp φ q (φ ≫ p) h.symm M (back φ p (φ ≫ p) rfl M (U p (U φ x))) = _
  rw [back_U, cmp_U]

end
end Transport
end OMA.S_mo_256278

namespace OMA.S_mo_256278.Transport
open scoped ChangeOfRings
open CategoryTheory Opposite TensorProduct ModuleCat
universe u
noncomputable section

variable (R S C : Type u) [CommRing R] [CommRing S] [CommRing C] [Algebra R S] [Algebra R C]

abbrev first : S →+* S ⊗[R] C := (Algebra.TensorProduct.includeLeft (R := R) (S := R)).toRingHom
abbrev second : C →+* S ⊗[R] C := Algebra.TensorProduct.includeRight.toRingHom

variable (N : ModuleCat.{u} S) [Module R N] [IsScalarTower R S N]

def twist : S ⊗[R] C ≃ₗ[S] (restrictScalars (first R S C)).obj (of _ (S ⊗[R] C)) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' s x := by
    change s • x = (s ⊗ₜ[R] (1 : C)) * x
    induction x with
    | zero => simp
    | add _ _ ha hb => rw [smul_add, mul_add, ha, hb]
    | tmul b c => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl

/-- Identify C ⊗ N with the pullback of N along the first inclusion into
S ⊗ C. The twist accounts for the two presentations of the S-action. -/
def pack : C ⊗[R] N ≃+ (extendScalars (first R S C)).obj N :=
  (TensorProduct.comm R C N).toAddEquiv.trans <|
    (AlgebraTensorModule.cancelBaseChange R S S N C).symm.toAddEquiv.trans <|
    (TensorProduct.comm S N (S ⊗[R] C)).toAddEquiv.trans
      ((twist R S C).rTensor N).toAddEquiv

lemma pack_tmul (c : C) (n : N) :
    pack R S C N (c ⊗ₜ[R] n) =
      second R S C c • U (CommRingCat.ofHom (first R S C)) (M := N) n := by
  change (second R S C c) ⊗ₜ[S,first R S C] n = (second R S C c * 1) ⊗ₜ[S,first R S C] n
  rw [mul_one]
end
end OMA.S_mo_256278.Transport

namespace OMA.S_mo_256278.Transport

open CategoryTheory Opposite TensorProduct ModuleCat
open scoped ChangeOfRings
universe u

variable {A B : CommRingCat.{u}} {φ : A ⟶ B}

/-- An isomorphism after extension of scalars respects descent if the
images of the original generators satisfy the compatibility equations. -/
theorem iso_of_invariant (D : ModuleDescentData φ)
    (M : ModuleCat.{u} A) (e : T φ M ≅ V D)
    (hw : ∀ {C : CommRingCat.{u}} (p q : B ⟶ C) (h : φ ≫ p = φ ≫ q) (x : M),
      tr D p q h (U p (e.hom (U φ x))) = U q (e.hom (U φ x))) :
    Nonempty ((toModuleDescentData φ).obj M ≅ D) := by
  have he {C : CommRingCat.{u}} (p q : B ⟶ C) (h : φ ≫ p = φ ≫ q) :
      (extendScalars p.hom).map e.hom ≫ tr D p q h =
        tr ((toModuleDescentData φ).obj M) p q h ≫ (extendScalars q.hom).map e.hom := by
    apply (cancel_epi ((extendScalarsComp φ.hom p.hom).hom.app M)).mp
    apply ExtendScalars.hom_ext
    intro x
    change tr D p q h ((extendScalars p.hom).map e.hom
       (cmp φ p (φ ≫ p) rfl M (U (φ ≫ p) x))) =
      (extendScalars q.hom).map e.hom
        (tr ((toModuleDescentData φ).obj M) p q h
          (cmp φ p (φ ≫ p) rfl M (U (φ ≫ p) x)))
    rw [cmp_U]
    change tr D p q h (U p (e.hom (U φ x))) =
      (extendScalars q.hom).map e.hom
        (tr ((toModuleDescentData φ).obj M) p q h (U p (U φ x)))
    rw [hw, tr_canonical]
    rfl
  refine ⟨Pseudofunctor.DescentData.isoMk (fun _ => e) ?_⟩
  intro Y r i j p q hp hq
  cases i
  cases j
  subst r
  exact he p.unop q.unop (congrArg Quiver.Hom.unop hq.symm)

theorem iso_of_coaction (D : ModuleDescentData φ) :
    letI := φ.hom.toAlgebra
    let N := V D
    letI : Module A N := Module.compHom N φ.hom
    letI : IsScalarTower A B N := IsScalarTower.of_compHom A B N
    ∀ (ρ : N →ₗ[B] B ⊗[A] N) (ε : B ⊗[A] N →ₗ[B] N),
      (∀ b x, ε (b ⊗ₜ[A] x) = b • x) →
      (∀ {C : CommRingCat.{u}} (p q : B ⟶ C) (h : φ ≫ p = φ ≫ q) (x : N),
        ρ x = 1 ⊗ₜ[A] x → tr D p q h (U p x) = U q x) →
      ∀ (M : ModuleCat.{u} A) (f : M →ₗ[A] N),
        (∀ m, ρ (f m) = 1 ⊗ₜ[A] f m) → Function.Bijective (ε ∘ₗ f.baseChange B) →
        Nonempty ((toModuleDescentData φ).obj M ≅ D) := by
  let := φ.hom.toAlgebra
  intro N
  let : Module A N := Module.compHom N φ.hom
  have : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  intro ρ ε hε hv M f hf hb
  let e : T φ M ≅ V D := (LinearEquiv.ofBijective (ε ∘ₗ f.baseChange B) hb).toModuleIso
  apply iso_of_invariant D M e
  intro C p q h x
  have he : e.hom (U φ x) = f x := by
    change ε ((1 : B) ⊗ₜ[A] f x) = f x
    rw [hε, one_smul]
  rw [he]
  exact hv p q h (f x) (hf x)

end OMA.S_mo_256278.Transport

namespace OMA.S_mo_256278.Transport
open CategoryTheory Opposite TensorProduct ModuleCat
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} [Algebra A B]

abbrev base (A B : CommRingCat.{u}) [Algebra A B] : A ⟶ B :=
  CommRingCat.ofHom (algebraMap A B)

abbrev l (A B : CommRingCat.{u}) [Algebra A B] : B ⟶ CommRingCat.of (B ⊗[A] B) :=
  CommRingCat.ofHom (first A B B)
abbrev r (A B : CommRingCat.{u}) [Algebra A B] : B ⟶ CommRingCat.of (B ⊗[A] B) :=
  CommRingCat.ofHom (second A B B)

lemma lr (A B : CommRingCat.{u}) [Algebra A B] :
    base A B ≫ r A B = base A B ≫ l A B := by
  ext a
  change (1 : B) ⊗ₜ[A] algebraMap A B a = algebraMap A B a ⊗ₜ[A] (1 : B)
  have ha : a • (1 : B) = algebraMap A B a := by rw [Algebra.smul_def, mul_one]
  rw [← ha, TensorProduct.smul_tmul]

variable (D : ModuleDescentData (base A B)) [Module A (V D)] [IsScalarTower A B (V D)]

lemma pack_smul (b : B) (z : B ⊗[A] V D) :
    pack A B B (V D) (b • z) = (r A B).hom b • pack A B B (V D) z := by
  induction z with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | tmul c n =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, pack_tmul, pack_tmul, map_mul, mul_smul]
    rfl

/-- Evaluate the transition from the second inclusion to the first on
a generator and identify the target with the tensor product over A. -/
def co (D : ModuleDescentData (base A B)) [Module A (V D)] [IsScalarTower A B (V D)] :
    V D →ₗ[B] B ⊗[A] V D where
  toFun x := (pack A B B (V D)).symm (tr D (r A B) (l A B) (lr A B) (U (r A B) x))
  map_add' _ _ := by rw [map_add, map_add, map_add]
  map_smul' b x := by
    apply (pack A B B (V D)).injective
    rw [RingHom.id_apply, pack_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
      U_smul, map_smul]

lemma pack_co (x : V D) : pack A B B (V D) (co D x) =
    tr D (r A B) (l A B) (lr A B) (U (r A B) x) :=
  (pack A B B (V D)).apply_symm_apply _

def pair (p q : B ⟶ C) (h : base A B ≫ p = base A B ≫ q) :
    CommRingCat.of (B ⊗[A] B) ⟶ C :=
  letI := (base A B ≫ p).hom.toAlgebra
  let f : B →ₐ[A] C := ⟨q.hom, fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.symm) a⟩
  let g : B →ₐ[A] C := ⟨p.hom, fun _ => rfl⟩
  CommRingCat.ofHom (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).toRingHom

lemma pair_l (p q : B ⟶ C) (h : base A B ≫ p = base A B ≫ q) :
    l A B ≫ pair p q h = q := by
  ext b
  change q.hom b * p.hom 1 = q.hom b
  rw [map_one, mul_one]

lemma pair_r (p q : B ⟶ C) (h : base A B ≫ p = base A B ≫ q) :
    r A B ≫ pair p q h = p := by
  ext b
  change q.hom 1 * p.hom b = p.hom b
  rw [map_one, one_mul]

omit [Module A (V D)] [IsScalarTower A B (V D)] in
lemma eval_aux {E : CommRingCat.{u}} (f g : B ⟶ E) (w : base A B ≫ g = base A B ≫ f)
    (p q : B ⟶ C) (h : base A B ≫ p = base A B ≫ q) (j : E ⟶ C)
    (hp : g ≫ j = p) (hq : f ≫ j = q)
    {P : Type u} [AddCommGroup P] (F : P ≃+ T f (V D)) :
    ∃ e : P →+ T q (V D),
      (∀ (z : P) (b : B) (x : V D), F z = g.hom b • U f x → e z = p.hom b • U q x) ∧
      (∀ (z : P) (x : V D), F z = tr D g f w (U g x) → e z = tr D p q h (U p x)) := by
  refine ⟨(push f j q hq (V D)).comp F.toAddMonoidHom, ?_, ?_⟩
  · intro z b x hz
    have he : j.hom (g.hom b) = p.hom b := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hp) b
    change push f j q hq (V D) (F z) = _
    rw [hz, push_smul, push_U, he]
  · intro z x hz
    change push f j q hq (V D) (F z) = _
    rw [hz, tr_pull D g f w j p q h hp hq]

/-- Any pair agreeing over the base factors through the tensor product.
Thus its transition on generators is determined by the coaction. -/
lemma eval_exists (p q : B ⟶ C) (h : base A B ≫ p = base A B ≫ q) :
    ∃ e : B ⊗[A] V D →+ T q (V D),
      (∀ (b : B) (x : V D), e (b ⊗ₜ[A] x) = p.hom b • U q x) ∧
      (∀ x : V D, e (co D x) = tr D p q h (U p x)) := by
  obtain ⟨e, he, he'⟩ := eval_aux D (l A B) (r A B) (lr A B) p q h
    (pair p q h) (pair_r p q h) (pair_l p q h) (pack A B B (V D))
  exact ⟨e, fun b x => he _ b x (pack_tmul A B B (V D) b x), fun x => he' _ x (pack_co D x)⟩

def eval (p q : B ⟶ C) (h : base A B ≫ p = base A B ≫ q) :=
  (eval_exists D p q h).choose

lemma eval_tmul (p q : B ⟶ C) (h : base A B ≫ p = base A B ≫ q) (b : B) (x : V D) :
    eval D p q h (b ⊗ₜ[A] x) = p.hom b • U q x :=
  (eval_exists D p q h).choose_spec.1 b x

lemma eval_co (p q : B ⟶ C) (h : base A B ≫ p = base A B ≫ q) (x : V D) :
    eval D p q h (co D x) = tr D p q h (U p x) :=
  (eval_exists D p q h).choose_spec.2 x

end
end OMA.S_mo_256278.Transport

namespace OMA.S_mo_256278.Transport
open CategoryTheory Opposite TensorProduct ModuleCat
universe u
noncomputable section

variable (A B : CommRingCat.{u}) [Algebra A B]
abbrev Triple := CommRingCat.of (B ⊗[A] (B ⊗[A] B))
abbrev i₁ : B ⟶ Triple A B := l A B ≫ CommRingCat.ofHom (second A B (B ⊗[A] B))
abbrev i₂ : B ⟶ Triple A B := r A B ≫ CommRingCat.ofHom (second A B (B ⊗[A] B))
abbrev i₃ : B ⟶ Triple A B := CommRingCat.ofHom (first A B (B ⊗[A] B))

lemma h₁₂ : base A B ≫ i₁ A B = base A B ≫ i₂ A B := by
  unfold i₁ i₂
  rw [← Category.assoc, ← Category.assoc, lr]

lemma h₂₃ : base A B ≫ i₂ A B = base A B ≫ i₃ A B := by
  ext a
  change (1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] algebraMap A B a) =
    algebraMap A B a ⊗ₜ[A] ((1 : B) ⊗ₜ[A] (1 : B))
  have ha : a • (1 : B) = algebraMap A B a := by rw [Algebra.smul_def, mul_one]
  rw [← ha, TensorProduct.smul_tmul a, TensorProduct.tmul_smul]

variable {A B} (D : ModuleDescentData (base A B)) [Module A (V D)] [IsScalarTower A B (V D)]

def triplePack : B ⊗[A] (B ⊗[A] V D) ≃+ T (i₃ A B) (V D) :=
  (TensorProduct.assoc A B B (V D)).symm.toAddEquiv.trans (pack A B (B ⊗[A] B) (V D))

lemma triple_tmul (b c : B) (x : V D) :
    triplePack D (b ⊗ₜ[A] (c ⊗ₜ[A] x)) =
      (i₁ A B).hom b • (i₂ A B).hom c • U (i₃ A B) x := by
  change pack A B (B ⊗[A] B) (V D) ((b ⊗ₜ[A] c) ⊗ₜ[A] x) = _
  rw [pack_tmul, ← mul_smul]
  have he : (i₁ A B).hom b * (i₂ A B).hom c = second A B (B ⊗[A] B) (b ⊗ₜ[A] c) := by
    change second A B (B ⊗[A] B) (b ⊗ₜ[A] (1 : B)) *
      second A B (B ⊗[A] B) ((1 : B) ⊗ₜ[A] c) = _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [he]

lemma triple_eval (b : B) (z : B ⊗[A] V D) :
    triplePack D (b ⊗ₜ[A] z) =
      (i₁ A B).hom b • eval D (i₂ A B) (i₃ A B) (h₂₃ A B) z := by
  induction z with
  | zero => rw [tmul_zero, map_zero, map_zero, smul_zero]
  | add _ _ hx hy => rw [tmul_add, map_add, map_add, smul_add, hx, hy]
  | tmul c x => rw [triple_tmul, eval_tmul]

lemma triple_co (z : B ⊗[A] V D) :
    triplePack D (((co D).restrictScalars A).lTensor B z) =
      tr D (i₂ A B) (i₃ A B) (h₂₃ A B) (eval D (i₁ A B) (i₂ A B) (h₁₂ A B) z) := by
  induction z with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul b x =>
    change triplePack D (b ⊗ₜ[A] co D x) = _
    rw [triple_eval, eval_co, eval_tmul, map_smul]

lemma triple_unit (z : B ⊗[A] V D) :
    triplePack D ((TensorProduct.mk A B (V D) 1).lTensor B z) =
      eval D (i₁ A B) (i₃ A B) ((h₁₂ A B).trans (h₂₃ A B)) z := by
  induction z with
  | zero => rw [map_zero, map_zero, map_zero]
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul b x =>
    change triplePack D (b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] x)) = _
    rw [triple_tmul, eval_tmul, map_one, one_smul]

/-- Under the triple tensor identification the two sides are the
composite and direct transitions in the cocycle identity. -/
lemma co_assoc (x : V D) :
    ((co D).restrictScalars A).lTensor B (co D x) =
      (TensorProduct.mk A B (V D) 1).lTensor B (co D x) := by
  apply (triplePack D).injective
  rw [triple_co, triple_unit, eval_co, eval_co, ← ModuleCat.comp_apply, tr_comp]
end
end OMA.S_mo_256278.Transport

namespace OMA.S_mo_256278.Transport
open CategoryTheory Opposite TensorProduct ModuleCat
universe u
variable {A B : CommRingCat.{u}} [Algebra A B]
variable (D : ModuleDescentData (base A B)) [Module A (V D)] [IsScalarTower A B (V D)]

/-- Pullback along the identity reads the counit of the coaction. -/
theorem co_counit :
    ∃ ε : B ⊗[A] V D →ₗ[B] V D, (∀ b x, ε (b ⊗ₜ[A] x) = b • x) ∧ ∀ x, ε (co D x) = x := by
  let ε : B ⊗[A] V D →ₗ[B] V D := AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton B (V D →ₗ[A] V D) LinearMap.id)
  have hε (b : B) (x : V D) : ε (b ⊗ₜ[A] x) = b • x := rfl
  refine ⟨ε, hε, ?_⟩
  have he (z : B ⊗[A] V D) : U (𝟙 B) (ε z) = eval D (𝟙 B) (𝟙 B) rfl z := by
    induction z with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul b x => rw [hε, U_smul, eval_tmul]
  intro x
  apply ((extendScalarsId B).app (V D)).symm.toLinearEquiv.injective
  change U (𝟙 B) (ε (co D x)) = U (𝟙 B) x
  rw [he, eval_co, tr_self]
  rfl

end OMA.S_mo_256278.Transport

namespace OMA.S_mo_256278.Transport
open CategoryTheory Opposite TensorProduct ModuleCat
open scoped ChangeOfRings
universe u
noncomputable section

variable {A B C : CommRingCat.{u}}

private lemma tr_comm {φ : A ⟶ B} (M N : ModuleCat.{u} A)
    (g : (toModuleDescentData φ).obj M ⟶ (toModuleDescentData φ).obj N)
    (p q : B ⟶ C) (h : φ ≫ p = φ ≫ q) (x : M) :
    let f : T φ M ⟶ T φ N := g.hom ()
    tr ((toModuleDescentData φ).obj N) p q h (U p (f (U φ x))) = U q (f (U φ x)) := by
  intro f
  have he : (extendScalars p.hom).map f ≫ tr ((toModuleDescentData φ).obj N) p q h =
      tr ((toModuleDescentData φ).obj M) p q h ≫ (extendScalars q.hom).map f :=
    g.comm (φ ≫ p).op (i₁ := ()) (i₂ := ()) p.op q.op rfl (by rw [h]; rfl)
  have ht := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) (U p (U φ x))
  change tr ((toModuleDescentData φ).obj N) p q h (U p (f (U φ x))) =
    (extendScalars q.hom).map f (tr ((toModuleDescentData φ).obj M) p q h (U p (U φ x))) at ht
  rw [tr_canonical] at ht
  exact ht

def compatibleElement {φ : A ⟶ B} (D : ModuleDescentData φ) (x : V D) : Prop :=
  ∀ {C : CommRingCat.{u}} (p q : B ⟶ C) (h : φ ≫ p = φ ≫ q),
    tr D p q h (U p x) = U q x

section
variable [Algebra A B]
lemma co_invariant (D : ModuleDescentData (base A B))
    [Module A (V D)] [IsScalarTower A B (V D)] (x : V D)
    (h : compatibleElement D x) :
    co D x = 1 ⊗ₜ[A] x := by
  apply (pack A B B (V D)).injective
  rw [pack_co, h _ _ (lr A B), pack_tmul, map_one, one_smul]

lemma invariant_canonical (N : ModuleCat.{u} A)
    (ρ : B ⊗[A] N →ₗ[B] B ⊗[A] (B ⊗[A] N))
    (hρ : ∀ y, ρ (1 ⊗ₜ[A] y) = 1 ⊗ₜ[A] (1 ⊗ₜ[A] y))
    (z : B ⊗[A] N) (hz : ρ z = 1 ⊗ₜ[A] z) :
    (TensorProduct.mk A B N 1).lTensor B z = 1 ⊗ₜ[A] z := by
  rw [← hz]
  clear hz
  induction z with
  | zero => rw [map_zero, map_zero]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | tmul b y =>
    have he : b ⊗ₜ[A] y = b • ((1 : B) ⊗ₜ[A] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.lTensor_tmul, he, map_smul, hρ, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
end

def fixed {φ : A ⟶ B} (N : ModuleCat.{u} A) (z : T φ N) : Prop :=
  compatibleElement ((toModuleDescentData φ).obj N) z

lemma fixed_unit {φ : A ⟶ B} (N : ModuleCat.{u} A) (y : N) : fixed (φ := φ) N (U φ y) :=
  fun p q h => tr_canonical N p q h y

/-- Elements satisfying P are invariant for a common coaction.
Quantifying over the restricted module structure lets us use the
natural A-action on a tensor product in the canonical case. -/
def HasCo (φ : A ⟶ B) (X : Type u) [AddCommGroup X] [Module B X] (P : X → Prop) : Prop :=
  letI := φ.hom.toAlgebra
  ∀ (m : Module A X),
    letI := m
    ∀ (_ : IsScalarTower A B X), ∃ ρ : X →ₗ[B] B ⊗[A] X, ∀ z, P z → ρ z = 1 ⊗ₜ[A] z

lemma hasCo_of_datum {φ : A ⟶ B} (D : ModuleDescentData φ) :
    HasCo φ (V D) (compatibleElement D) := by
  let := φ.hom.toAlgebra
  let D' : ModuleDescentData (base A B) := D
  change HasCo φ (V D') (compatibleElement D')
  intro m t
  exact ⟨co D', co_invariant D'⟩

lemma fixed_hasCo (φ : A ⟶ B) (N : ModuleCat.{u} A) :
    HasCo φ (T φ N) (fixed (φ := φ) N) :=
  hasCo_of_datum ((toModuleDescentData φ).obj N)

lemma fixed_eq (φ : A ⟶ B) (N : ModuleCat.{u} A) :
    letI := φ.hom.toAlgebra
    ∀ z : B ⊗[A] N, fixed (φ := φ) N z →
    (TensorProduct.mk A B N 1).lTensor B z = 1 ⊗ₜ[A] z := by
  let := φ.hom.toAlgebra
  intro z hz
  have ht : HasCo φ (B ⊗[A] N) (fixed (φ := φ) N) := fixed_hasCo φ N
  obtain ⟨ρ, hρ⟩ := @ht inferInstance inferInstance
  exact invariant_canonical N ρ (fun y => hρ _ (fixed_unit (φ := φ) N y)) z (hρ z hz)

lemma fixed_hom {φ : A ⟶ B} (M N : ModuleCat.{u} A)
    (g : (toModuleDescentData φ).obj M ⟶ (toModuleDescentData φ).obj N) (x : M) :
    let f : T φ M ⟶ T φ N := g.hom ()
    fixed (φ := φ) N (f (U φ x)) := fun p q h => tr_comm M N g p q h x

theorem canonicalCompatible (φ : A ⟶ B) : CanonicalCompatible φ := by
  let := φ.hom.toAlgebra
  intro M N g x f
  exact fixed_eq φ N (f (1 ⊗ₜ[A] x)) (fixed_hom M N g x)

end
end OMA.S_mo_256278.Transport

namespace OMA.S_mo_256278.Transport
open CategoryTheory TensorProduct ModuleCat
universe u

/-- The transition from the second copy of B to the first gives a coaction.
Pullback gives the transitions over arbitrary test algebras, so its invariant
elements have compatible pullbacks along every pair. -/
theorem coaction_exists (A B : CommRingCat.{u}) (φ : A ⟶ B) : CoactionExists φ := by
  let := φ.hom.toAlgebra
  intro D N
  let D' : ModuleDescentData (base A B) := D
  let : Module A (V D') := Module.compHom (V D') φ.hom
  have : IsScalarTower A B (V D') := IsScalarTower.of_compHom A B (V D')
  obtain ⟨ε, hε, hu⟩ := co_counit D'
  refine ⟨co D', ε, hε, co_assoc D', hu, iso_of_coaction D (co D') ε hε ?_⟩
  intro C p q h x hx
  change tr D' p q h (U p x) = U q x
  rw [← eval_co, hx, eval_tmul, map_one, one_smul]
end OMA.S_mo_256278.Transport

namespace OMA.S_mo_256278
open CategoryTheory Opposite TensorProduct
universe u

theorem Gluing.coactionModels : CoactionModels Gluing.inclusion.{u} := by
  let : Algebra Gluing.Glue.{u} Gluing.ProductRing.{u} := Gluing.inclusion.hom.toAlgebra
  intro N _ _ _ ht hf hp ρ ε hε hc hu
  have : IsScalarTower Gluing.Glue.{u} Gluing.ProductRing.{u} N := ht
  have : Module.Finite Gluing.ProductRing.{u} N := hf
  have : Module.Projective Gluing.ProductRing.{u} N := hp
  exact Gluing.free_of_coaction ρ ε hε hu hc

private theorem descent_result :
    (∀ (A B : CommRingCat.{u}) (φ : A ⟶ B),
      IsPure φ → IsEffectiveDescentForFiniteProjective φ) ∧
    (∀ (A B : CommRingCat.{u}) (φ : A ⟶ B),
      IsEffectiveDescentForModules φ → IsEffectiveDescentForFiniteProjective φ) ∧
    (∃ (A B : CommRingCat.{u}) (φ : A ⟶ B),
      IsEffectiveDescentForFiniteProjective φ ∧ ¬ IsEffectiveDescentForModules φ) := by
  refine ⟨?_, fun _ _ _ h => finite_of_effective h, ?_⟩
  · intro A B φ h
    exact ⟨fun M N _ _ => pure_map_bijective h (Transport.canonicalCompatible φ) M N,
      ess_of_coaction (Transport.coaction_exists A B φ) (coactionModels_of_pure h)⟩
  · refine ⟨_, _, Gluing.inclusion.{u}, ?_, Gluing.not_effective⟩
    exact ⟨fun M N _ hN => Gluing.map_bijective (Transport.canonicalCompatible _) M N hN,
      ess_of_coaction (Transport.coaction_exists _ _ _) Gluing.coactionModels⟩

end OMA.S_mo_256278

theorem OMA.solution : type_of% @OMA.S_mo_256278.main := OMA.S_mo_256278.descent_result
