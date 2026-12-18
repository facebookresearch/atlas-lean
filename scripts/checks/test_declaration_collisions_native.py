"""Real Lean regressions for the declaration-collision check (build-tier only)."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

import audit_compiled_modules as audit

ROOT = Path(__file__).resolve().parents[2]
SOURCES = {
    # Two modules that never import each other declare the same name.
    'MathlibExt.CollisionFixture.Original':
        'module\n@[expose] public section\npublic theorem collisionFixture : True := trivial\n',
    'Domains.CollisionFixture.Copy': 'theorem collisionFixture : 1 = 1 := rfl\n',
    # Private names are qualified by their module, so they never collide.
    'CSLibExt.CollisionFixture.PrivateA': 'module\nprivate def helperFixture : Nat := 1\n',
    'WantedExt.CollisionFixture.PrivateB': 'module\nprivate def helperFixture : Nat := 2\n',
    # A non-ASCII file name is read literally.
    'MathlibExt.CollisionFixture.Étale': 'module\npublic def etaleFixture : Nat := 1\n',
    # The compiled audit imports the test libraries with the others, so the check does too.
    'MathlibExtTest.CollisionFixture.Test': 'theorem collisionFixture : 2 = 2 := rfl\n',
    # A test's own private helper is qualified by its module.
    'CSLibExtTest.CollisionFixture.PrivateTest':
        'module\nprivate theorem collisionFixture : 3 = 3 := rfl\n',
    # Two modules that sort first and last declare one name, so that only an import of every
    # module at once, not one in smaller groups, meets both.
    'CSLibExt.CollisionFixture.AFirst': 'theorem farCollisionFixture : True := trivial\n',
    'WantedExt.CollisionFixture.ZLast': 'theorem farCollisionFixture : 1 = 1 := rfl\n',
    # Two modules whose declarations differ but whose initializers register the same option:
    # they load together only if their initializers are not run. They also sort first and last.
    'CSLibExt.CollisionFixture.AOption':
        'import Lean\ninitialize optionFixtureA : Lean.Option Bool ←\n'
        '  Lean.Option.register `collisionFixture.option { defValue := false, descr := "A" }\n',
    'WantedExt.CollisionFixture.ZOption':
        'import Lean\ninitialize optionFixtureZ : Lean.Option Bool ←\n'
        '  Lean.Option.register `collisionFixture.option { defValue := true, descr := "Z" }\n',
    # An open conjecture and a test module of its own library that never import each other.
    'OpenConjectures.CollisionFixture.Statement': 'def openCollisionFixture : Prop := True\n',
    'OpenConjecturesTest.CollisionFixture.Copy': 'def openCollisionFixture : Prop := False\n',
    # An initializer whose error reads like Lean's collision error, without being one.
    'DomainsTest.CollisionFixture.FailingInit':
        'import Lean\ninitialize do\n  throw <| IO.userError "schema import validation failed, '
        'environment already contains \'sample\' from defaults"\n',
    # A module a part can load first through the module that imports it, and only later
    # directly, with its private part.
    'CSLibExt.CollisionFixture.AUser':
        'module\npublic import CSLibExt.CollisionFixture.ZBase\n'
        'public def userFixture : Nat := baseFixture\n',
    'CSLibExt.CollisionFixture.ZBase':
        'module\npublic def baseFixture : Nat := 1\ndef baseHelperFixture : Nat := 2\n',
}

DOTTED_SOURCE = 'library/MathlibExt/CollisionFixture/Finite.Product.lean'
# `CSLibExtTest/CollisionFixture/PrivateTest.lean` renamed so that it keeps its flattened module
# name, now declaring a public `collisionFixture`.
RENAMED_SOURCE = 'library/tests/CSLibExtTest/CollisionFixture.PrivateTest.lean'


def source_path(module: str) -> str:
    """The file of *module*, in its library's folder (audit.source_dir)."""
    library, *rest = module.split('.')
    return '/'.join([audit.source_dir(library), *rest]) + '.lean'


TEXTS = {**{source_path(module): text for module, text in SOURCES.items()},
         DOTTED_SOURCE: 'module\npublic def dottedFixture : Nat := 1\n',
         RENAMED_SOURCE: 'theorem collisionFixture : 4 = 4 := rfl\n'}


class DeclarationCollisionTests(unittest.TestCase):
    # These cases import every module at once, whatever event CI runs them for.
    ENV: dict[str, str | None] = {'ATLAS_DECLARATION_COLLISIONS': 'full'}

    @classmethod
    def setUpClass(cls):
        if shutil.which('lake') is None:
            raise RuntimeError('native declaration-collision regressions require Lake')
        cls.storage = tempfile.TemporaryDirectory(prefix='atlas-collision-regression-')
        cls.fixture = Path(cls.storage.name)
        shutil.copyfile(ROOT / 'lean-toolchain', cls.fixture / 'lean-toolchain')
        # The fixtures import nothing beyond Lean itself, so their package needs no dependency
        # and builds with the toolchain alone, offline. Each library keeps its sources in its
        # folder (audit.source_dir), as the repository's lakefile.toml says with srcDir.
        (cls.fixture / 'lakefile.toml').write_text(
            'name = "collisionFixture"\n' + ''.join(
                f'\n[[lean_lib]]\nname = "{library}"\n'
                f'srcDir = "{audit.source_dir(library).rsplit("/", 1)[0]}"\n'
                f'globs = ["{library}.+"]\n'
                for library in audit.ROOTS), encoding='utf-8')
        (cls.fixture / 'scripts' / 'checks').mkdir(parents=True)
        for name in ('check_declaration_collisions.sh', 'check_declaration_collisions.lean',
                     'check_declaration_collisions_bounded.lean', 'list_v2_modules.sh',
                     'audit_compiled_modules.py'):
            shutil.copy2(ROOT / 'scripts' / 'checks' / name, cls.fixture / 'scripts' / 'checks' / name)
        # The compiled audit's inventory needs every library it audits.
        for library in audit.ROOTS:
            (cls.fixture / audit.source_dir(library)).mkdir(parents=True)
        # Lake builds a file whose name contains a dot as one module component.
        for path, text in TEXTS.items():
            (cls.fixture / path).parent.mkdir(parents=True, exist_ok=True)
            (cls.fixture / path).write_text(text)
        result = subprocess.run(['lake', 'build', *('+' + module for module in SOURCES),
                                 '+MathlibExt.CollisionFixture.«Finite.Product»'],
                                cwd=cls.fixture, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            raise RuntimeError(result.stdout[-5000:])
        subprocess.run(['git', 'init', '-q'], cwd=cls.fixture, check=True)

    @classmethod
    def tearDownClass(cls):
        cls.storage.cleanup()

    def check(self, *modules: str, paths: tuple[str, ...] = (), untracked: tuple[str, ...] = (),
              deleted: tuple[str, ...] = (), directories: tuple[str, ...] = (),
              env: dict[str, str | None] | None = None) -> subprocess.CompletedProcess:
        # The compiled audit imports every source file of its libraries, tracked or not, so
        # the working tree holds only this case's sources; every .olean stays built. After
        # they are tracked, `deleted` sources are removed and `directories` replace sources.
        # `env` adds variables to the class's, or removes them (None).
        tracked = [*map(source_path, modules), *paths]
        for path, text in TEXTS.items():
            target = self.fixture / path
            if target.is_dir():
                target.rmdir()
            if path in tracked or path in untracked:
                target.write_text(text)
            else:
                target.unlink(missing_ok=True)
        subprocess.run(['git', 'rm', '-q', '--cached', '-r', '--ignore-unmatch', '.'],
                       cwd=self.fixture, check=True)
        subprocess.run(['git', 'add', *tracked], cwd=self.fixture, check=True)
        for path in (*deleted, *directories):
            (self.fixture / path).unlink()
        for path in directories:
            (self.fixture / path).mkdir()
        environment = dict(os.environ)
        for name, value in {**self.ENV, **(env or {})}.items():
            if value is None:
                environment.pop(name, None)
            else:
                environment[name] = value
        return subprocess.run(['scripts/checks/check_declaration_collisions.sh'], cwd=self.fixture,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                              env=environment)

    def assertOk(self, result: subprocess.CompletedProcess, count: int):
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f'ok [declaration collisions]: {count} modules import together.',
                      result.stdout)

    def assertCollision(self, result: subprocess.CompletedProcess, declaration: str,
                        *modules: str):
        # Lean reports the module it was importing and a module it says already holds the name.
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        report = re.search(r'^FAIL \[declaration collisions\]: could not import the modules '
                           r'together: import (\S+) failed, environment already contains '
                           rf"'{re.escape(declaration)}' from (\S+)$", result.stderr, re.MULTILINE)
        self.assertIsNotNone(report, result.stderr)
        self.assertEqual(sorted(report.groups()), sorted(modules))
        self.assertIn('If two modules declare one name, keep one declaration', result.stderr)

    def test_collision_between_unrelated_modules_names_both(self):
        result = self.check('MathlibExt.CollisionFixture.Original',
                            'Domains.CollisionFixture.Copy')
        self.assertCollision(result, 'collisionFixture', 'MathlibExt.CollisionFixture.Original',
                             'Domains.CollisionFixture.Copy')

    def test_open_conjectures_collision_with_its_tests_is_found(self):
        result = self.check('OpenConjectures.CollisionFixture.Statement',
                            'OpenConjecturesTest.CollisionFixture.Copy')
        self.assertCollision(result, 'openCollisionFixture', 'OpenConjectures.CollisionFixture.Statement',
                             'OpenConjecturesTest.CollisionFixture.Copy')

    def test_distinct_and_private_names_pass(self):
        result = self.check('MathlibExt.CollisionFixture.Original',
                            'CSLibExt.CollisionFixture.PrivateA',
                            'WantedExt.CollisionFixture.PrivateB')
        self.assertOk(result, 3)

    def test_non_ascii_module_names_are_found(self):
        result = self.check('MathlibExt.CollisionFixture.Original',
                            'MathlibExt.CollisionFixture.Étale')
        self.assertOk(result, 2)

    def test_module_paths_that_are_not_identifiers_are_rejected(self):
        # Lake names these modules after their files, but Lean reads `Bad-name` as no
        # module and `«Quoted»` as `Quoted`, so neither could be imported by name.
        listing = self.fixture / 'misnamed-modules.txt'
        listing.write_text('MathlibExt.CollisionFixture.Original\n'
                           'MathlibExt.CollisionFixture.Bad-name\n'
                           'MathlibExt.CollisionFixture.«Quoted»\n', encoding='utf-8')
        result = subprocess.run(['lake', 'env', 'lean', '--run',
                                 'scripts/checks/check_declaration_collisions.lean', str(listing)],
                                cwd=self.fixture, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, text=True)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        for path in ('library/MathlibExt/CollisionFixture/Bad-name.lean',
                     'library/MathlibExt/CollisionFixture/«Quoted».lean'):
            self.assertIn(f'FAIL [declaration collisions]: {path}: every directory and file '
                          'name of a module must be a Lean identifier; rename it.',
                          result.stderr)
        self.assertNotIn('Original', result.stderr)

    def test_a_dotted_file_name_is_rejected_by_path(self):
        self.assertTrue((self.fixture / '.lake/build/lib/lean/MathlibExt/CollisionFixture/'
                         'Finite.Product.olean').is_file())
        result = self.check('MathlibExt.CollisionFixture.Original', paths=(DOTTED_SOURCE,))
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn('Module path is not a Lean module name (a directory or file name contains '
                      f'a dot or a line break): {DOTTED_SOURCE}', result.stderr)
        self.assertIn('FAIL [declaration collisions]: could not list the compiled modules',
                      result.stderr)

    def test_collision_with_a_test_library_names_both(self):
        result = self.check('MathlibExt.CollisionFixture.Original',
                            'MathlibExtTest.CollisionFixture.Test')
        self.assertCollision(result, 'collisionFixture', 'MathlibExt.CollisionFixture.Original',
                             'MathlibExtTest.CollisionFixture.Test')

    def test_untracked_audited_source_fails(self):
        # The compiled audit reads the untracked copy too.
        result = self.check('MathlibExt.CollisionFixture.Original',
                            untracked=(source_path('Domains.CollisionFixture.Copy'),))
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn('FAIL [declaration collisions]: library/Domains/CollisionFixture/Copy.lean is not '
                      'tracked by Git, but the compiled audit reads it; add it, or remove it.',
                      result.stderr)
        self.assertNotIn('import together', result.stdout)

    # Modules that sort between the first and last fixtures and collide with neither.
    BETWEEN = ('CSLibExt.CollisionFixture.PrivateA', 'CSLibExtTest.CollisionFixture.PrivateTest',
               'Domains.CollisionFixture.Copy', 'MathlibExt.CollisionFixture.Étale',
               'WantedExt.CollisionFixture.PrivateB')

    def test_collision_between_the_first_and_last_modules_fails(self):
        result = self.check('CSLibExt.CollisionFixture.AFirst', *self.BETWEEN,
                            'WantedExt.CollisionFixture.ZLast')
        self.assertCollision(result, 'farCollisionFixture', 'CSLibExt.CollisionFixture.AFirst',
                             'WantedExt.CollisionFixture.ZLast')

    def test_initializers_that_conflict_fail(self):
        # The compiled audit imports as `lean` does, running every initializer.
        result = self.check('CSLibExt.CollisionFixture.AOption', *self.BETWEEN,
                            'WantedExt.CollisionFixture.ZOption')
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn('FAIL [declaration collisions]: could not import the modules together:',
                      result.stderr)
        self.assertIn('collisionFixture.option', result.stderr)
        self.assertNotIn('If two modules declare one name', result.stderr)

    def test_other_import_errors_are_reported_as_they_are(self):
        result = self.check('MathlibExt.CollisionFixture.Original',
                            'DomainsTest.CollisionFixture.FailingInit')
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("FAIL [declaration collisions]: could not import the modules together: "
                      "schema import validation failed, environment already contains 'sample' "
                      "from defaults\n", result.stderr)

    def test_collision_a_group_boundary_apart_names_both(self):
        # The pair is 1,024 places apart, as two of the audit's groups would hold them, with
        # 1,023 distinct compiled modules of Lean itself between them.
        prefix = subprocess.run(['lean', '--print-prefix'], cwd=self.fixture, check=True,
                                stdout=subprocess.PIPE, text=True).stdout.strip()
        library = Path(prefix) / 'lib/lean'
        between = sorted(path.relative_to(library).with_suffix('').as_posix().replace('/', '.')
                         for path in (library / 'Lean').rglob('*.olean'))[:1023]
        self.assertEqual(len(between), 1023)
        listing = self.fixture / 'far-apart-modules.txt'
        listing.write_text('\n'.join(['CSLibExt.CollisionFixture.AFirst', *between,
                                      'WantedExt.CollisionFixture.ZLast']) + '\n',
                           encoding='utf-8')
        result = subprocess.run(['lake', 'env', 'lean', '--run',
                                 'scripts/checks/check_declaration_collisions.lean', str(listing)],
                                cwd=self.fixture, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, text=True)
        self.assertCollision(result, 'farCollisionFixture', 'CSLibExt.CollisionFixture.AFirst',
                             'WantedExt.CollisionFixture.ZLast')

    def test_initializers_run(self):
        result = self.check('MathlibExt.CollisionFixture.Original',
                            'WantedExt.CollisionFixture.ZOption')
        self.assertOk(result, 2)

    def test_source_renamed_to_the_same_module_name_fails(self):
        # The untracked `CollisionFixture.PrivateTest.lean` flattens to the module name of the
        # tracked, deleted `CollisionFixture/PrivateTest.lean`, whose .olean is still built.
        old = source_path('CSLibExtTest.CollisionFixture.PrivateTest')
        result = self.check('MathlibExt.CollisionFixture.Original',
                            'CSLibExtTest.CollisionFixture.PrivateTest',
                            deleted=(old,), untracked=(RENAMED_SOURCE,))
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(f'FAIL [declaration collisions]: {RENAMED_SOURCE} is not tracked by Git, '
                      'but the compiled audit reads it; add it, or remove it.', result.stderr)
        self.assertIn(f"FAIL [declaration collisions]: {old} is tracked by Git, but the compiled "
                      "audit's walk of its libraries does not find it.", result.stderr)
        self.assertNotIn('import together', result.stdout)

    def test_directory_in_place_of_a_source_fails(self):
        old = source_path('CSLibExtTest.CollisionFixture.PrivateTest')
        result = self.check('MathlibExt.CollisionFixture.Original',
                            'CSLibExtTest.CollisionFixture.PrivateTest', directories=(old,))
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(f'FAIL [declaration collisions]: {old} is not a regular file.',
                      result.stderr)
        self.assertNotIn('import together', result.stdout)

    def test_private_test_helpers_pass(self):
        result = self.check('MathlibExt.CollisionFixture.Original',
                            'CSLibExtTest.CollisionFixture.PrivateTest')
        self.assertOk(result, 2)

    # Which check runs: the event CI names, unless ATLAS_DECLARATION_COLLISIONS says.
    AUTO = {'ATLAS_DECLARATION_COLLISIONS': None}

    def test_a_push_imports_every_module_at_once(self):
        result = self.check('MathlibExt.CollisionFixture.Original',
                            'MathlibExt.CollisionFixture.Étale',
                            env={**self.AUTO, 'GITHUB_EVENT_NAME': 'push'})
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('ok [declaration collisions]: 2 modules import together.', result.stdout)
        self.assertNotIn('in parts', result.stdout)

    def test_a_run_outside_ci_imports_every_module_at_once(self):
        result = self.check('MathlibExt.CollisionFixture.Original',
                            'MathlibExt.CollisionFixture.Étale',
                            env={**self.AUTO, 'GITHUB_EVENT_NAME': None})
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('ok [declaration collisions]: 2 modules import together.', result.stdout)

    def test_pull_requests_and_merge_groups_import_in_parts(self):
        for event in ('pull_request', 'merge_group'):
            with self.subTest(event=event):
                result = self.check('MathlibExt.CollisionFixture.Original',
                                    'MathlibExt.CollisionFixture.Étale',
                                    env={**self.AUTO, 'GITHUB_EVENT_NAME': event,
                                         'ATLAS_COLLISIONS_CHUNK': None})
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(f'note [declaration collisions]: {event}: importing the modules '
                              'in parts of at most 1024', result.stdout)
                self.assertIn('ok [declaration collisions]: 2 listed modules, in parts:',
                              result.stdout)

    def test_an_unknown_mode_is_refused(self):
        result = self.check('MathlibExt.CollisionFixture.Original',
                            env={'ATLAS_DECLARATION_COLLISIONS': 'partial'})
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("FAIL [declaration collisions]: ATLAS_DECLARATION_COLLISIONS must be auto, "
                      "full or bounded, not 'partial'", result.stderr)

    def test_a_part_size_that_is_not_a_positive_number_is_refused(self):
        for size in ('0', '-1', '1e3', ''):
            with self.subTest(size=size):
                result = self.check('MathlibExt.CollisionFixture.Original',
                                    env={'ATLAS_DECLARATION_COLLISIONS': 'bounded',
                                         'ATLAS_COLLISIONS_CHUNK': size})
                if size == '':
                    # An empty value is the default part size.
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    continue
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertIn('FAIL [declaration collisions]: ATLAS_COLLISIONS_CHUNK must be a '
                              f"whole number from 1 to 9999999, not '{size}'", result.stderr)


class BoundedDeclarationCollisionTests(DeclarationCollisionTests):
    """Every case again, imported in parts of two modules (one for the cases below)."""
    ENV = {'ATLAS_DECLARATION_COLLISIONS': 'bounded', 'ATLAS_COLLISIONS_CHUNK': '2'}

    def assertOk(self, result: subprocess.CompletedProcess, count: int):
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f'ok [declaration collisions]: {count} listed modules, in parts:',
                      result.stdout)

    def bounded(self, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run(['lake', 'env', 'lean', '--run',
                               'scripts/checks/check_declaration_collisions_bounded.lean', *args],
                              cwd=self.fixture, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              text=True)

    def test_module_paths_that_are_not_identifiers_are_rejected(self):
        listing = self.fixture / 'misnamed-modules.txt'
        listing.write_text('MathlibExt.CollisionFixture.Original\n'
                           'MathlibExt.CollisionFixture.Bad-name\n'
                           'MathlibExt.CollisionFixture.«Quoted»\n', encoding='utf-8')
        result = self.bounded('names', str(listing))
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        for path in ('library/MathlibExt/CollisionFixture/Bad-name.lean',
                     'library/MathlibExt/CollisionFixture/«Quoted».lean'):
            self.assertIn(f'FAIL [declaration collisions]: {path}: every directory and file '
                          'name of a module must be a Lean identifier; rename it.',
                          result.stderr)
        self.assertNotIn('Original', result.stderr)

    def test_collision_a_group_boundary_apart_names_both(self):
        # The pair in two parts, with 1,023 distinct compiled modules of Lean itself in the
        # first part with one of them.
        prefix = subprocess.run(['lean', '--print-prefix'], cwd=self.fixture, check=True,
                                stdout=subprocess.PIPE, text=True).stdout.strip()
        library = Path(prefix) / 'lib/lean'
        between = sorted(path.relative_to(library).with_suffix('').as_posix().replace('/', '.')
                         for path in (library / 'Lean').rglob('*.olean'))[:1023]
        self.assertEqual(len(between), 1023)
        work = Path(tempfile.mkdtemp(dir=self.fixture))
        listing = work / 'modules.txt'
        listing.write_text('\n'.join(['CSLibExt.CollisionFixture.AFirst', *between,
                                      'WantedExt.CollisionFixture.ZLast']) + '\n',
                           encoding='utf-8')
        (work / 'part-0000000').write_text('\n'.join(['CSLibExt.CollisionFixture.AFirst',
                                                      *between]) + '\n', encoding='utf-8')
        (work / 'part-0000001').write_text('WantedExt.CollisionFixture.ZLast\n', encoding='utf-8')
        (work / 'index').mkdir()
        self.assertEqual(self.bounded('names', str(listing)).returncode, 0)
        for part in ('part-0000000', 'part-0000001'):
            recorded = self.bounded('chunk', str(work / part), str(work / 'index'))
            self.assertEqual(recorded.returncode, 0, recorded.stdout + recorded.stderr)
        result = self.bounded('final', str(listing), str(work / 'index'))
        self.assertCollision(result, 'farCollisionFixture', 'CSLibExt.CollisionFixture.AFirst',
                             'WantedExt.CollisionFixture.ZLast')

    def test_a_collision_between_parts_names_both(self):
        # One module per part: only the final import meets the pair.
        result = self.check('MathlibExt.CollisionFixture.Original',
                            'Domains.CollisionFixture.Copy',
                            env={'ATLAS_COLLISIONS_CHUNK': '1'})
        self.assertIn('importing the modules in parts of at most 1;', result.stdout)
        self.assertCollision(result, 'collisionFixture', 'MathlibExt.CollisionFixture.Original',
                             'Domains.CollisionFixture.Copy')

    def test_initializers_in_different_parts_that_conflict_fail(self):
        result = self.check('CSLibExt.CollisionFixture.AOption',
                            'WantedExt.CollisionFixture.ZOption',
                            env={'ATLAS_COLLISIONS_CHUNK': '1'})
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn('FAIL [declaration collisions]: could not import the modules together:',
                      result.stderr)
        self.assertIn('collisionFixture.option', result.stderr)

    def test_every_part_records_the_modules_it_loads(self):
        result = self.check('MathlibExt.CollisionFixture.Original',
                            'CSLibExt.CollisionFixture.PrivateA',
                            'WantedExt.CollisionFixture.PrivateB',
                            env={'ATLAS_COLLISIONS_CHUNK': '1'})
        self.assertOk(result, 3)
        self.assertEqual(len(re.findall(r'^part part-\d{7}: 1 modules load together; ',
                                        result.stdout, re.MULTILINE)), 3)

    def test_the_records_do_not_depend_on_the_part_size(self):
        # `AUser` imports `ZBase`, so a part that holds `AUser` but not `ZBase` loads `ZBase`
        # through it, before the part that imports `ZBase` directly with its private part.
        modules = ('CSLibExt.CollisionFixture.AUser', 'CSLibExt.CollisionFixture.PrivateA',
                   'CSLibExt.CollisionFixture.ZBase', 'MathlibExt.CollisionFixture.Original',
                   'MathlibExt.CollisionFixture.Étale', 'WantedExt.CollisionFixture.PrivateB',
                   'WantedExt.CollisionFixture.ZOption')
        summaries = {}
        for size in (1, 2, 3, len(modules)):
            work = Path(tempfile.mkdtemp(dir=self.fixture))
            listing = work / 'modules.txt'
            listing.write_text(''.join(module + '\n' for module in modules), encoding='utf-8')
            (work / 'index').mkdir()
            for start in range(0, len(modules), size):
                part = work / f'part-{start // size:07d}'
                part.write_text(''.join(module + '\n' for module in modules[start:start + size]),
                                encoding='utf-8')
                recorded = self.bounded('chunk', str(part), str(work / 'index'))
                self.assertEqual(recorded.returncode, 0, recorded.stdout + recorded.stderr)
            summary = work / 'summary.tsv'
            result = self.bounded('final', str(listing), str(work / 'index'), str(summary))
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            summaries[size] = summary.read_text(encoding='utf-8')
        self.assertIn('CSLibExt.CollisionFixture.ZBase\t', summaries[1])
        self.assertEqual(len(set(summaries.values())), 1, summaries)


if __name__ == '__main__':
    unittest.main()
