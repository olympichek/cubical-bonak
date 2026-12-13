-- Resolve links between repository sources to their rendered pages.

local function encode(text)
  return (text:gsub("[^%w%-_.~]", function(char)
    return string.format("%%%02X", char:byte())
  end))
end

function Link(link)
  local file, suffix = link.target:match("^([^?#]+)(.*)$")
  if not file or file:match("^%a[%w+.-]*:") or file:match("^/") then return end
  local base = pandoc.path.directory(os.getenv("AGDA_DOC_SOURCE"))
  -- Module names follow the repository tree, including relative links to siblings.
  local parts = {}
  for part in pandoc.path.join({base, file}):gmatch("[^/]+") do
    if part == ".." then
      if #parts == 0 then return end
      table.remove(parts)
    elseif part ~= "." then
      table.insert(parts, part)
    end
  end
  local source = table.concat(parts, "/")
  local pages = { ["README.md"] = "index.html", ["docs/README.md"] = "documentation.html" }
  if pages[source] then
    link.target = pages[source] .. suffix
    return link
  end
  local name = source:match("^(.+)%.lagda%.md$") or source:match("^(.+)%.agda$")
  local documented = name and (name == "Everything" or name:match("^Bonak/") or name:match("^examples/"))
  if not documented then return end

  local fragment = suffix:match("(#.*)$") or ""
  local line_number = fragment:match("^#L(%d+)$")
  if line_number then
    local input = assert(io.open(source, "r"))
    local offset = 1
    for _ = 1, tonumber(line_number) - 1 do
      local line = assert(input:read("*l"), "Invalid source line in " .. link.target)
      offset = offset + utf8.len(line) + 1
    end
    local line = assert(input:read("*l"), "Invalid source line in " .. link.target)
    input:close()
    -- Agda uses one-based Unicode character positions, including the literate prose.
    fragment = "#" .. (offset + utf8.len(line:match("^%s*")))
  end
  -- Agda percent-encodes module names in the names of its HTML files,
  -- and a URL encodes that file name once more.
  link.target = encode(encode(name:gsub("/", "."))) .. ".html" .. fragment
  return link
end
